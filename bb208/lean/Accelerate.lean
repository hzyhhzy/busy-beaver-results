import Clock

/-! Big-step semantics for the stamp program. The third argument of
`grow` is already the predecessor of the height. In particular the
loop length is evaluated once, after all the return calls. -/
set_option autoImplicit false
namespace BBZ
noncomputable section

inductive Task where
  | main (W : JT) (m h : Nat)
  | outer (W : JT) (m : Nat) (rows : JT)
  | inner (W : JT) (m : Nat) (r : J) (rows : JT)
  | grow (W : JT) (m k count : Nat)

inductive Done : Task → Nat → Prop where
  | main {W m h r x} : Done (.outer W m W) r → Done (.grow W r (h-1) (r*h)) x →
      Done (.main W m h) (x^x)
  | outerNil {W m} : Done (.outer W m []) m
  | outerCons {W m r rs x y} : Done (.inner W m r r.src) x → Done (.outer W x rs) y →
      Done (.outer W m (r::rs)) y
  | innerNil {W m r} : Done (.inner W m r []) m
  | skip {W m r t ts y} : ¬Fires r t → Done (.inner W m r ts) y →
      Done (.inner W m r (t::ts)) y
  | call {W m r t ts x y} : Fires r t → Done (.main (copyJ W r t m) (m^m) r.k) x →
      Done (.inner W x r ts) y → Done (.inner W m r (t::ts)) y
  | zero {W m k} : Done (.grow W m k 0) m
  | step {W m k c x y} : Done (.main W m k) x → Done (.grow (addJ W m k) x k c) y →
      Done (.grow W m k (c+1)) y

def Executes (s : Node) := ∀ W m, flat W = s.tab → Aligned m W → 2 ≤ m →
  ∃ y, Done (.main W m s.ht) y ∧ F s m ≤ y ∧ m^m ≤ y

def visits (W : JT) (r : J) (i : Nat) : List Node :=
  if Passes r.proj i then [backTo (flat W) r.proj i] else []

variable {s : Node} {V W : JT} {k h m n i j : Nat} {r t : J}

theorem range_table (W : JT) : (List.range W.length).map (slot W) = W := by
  apply List.ext_getElem
  · simp
  · intro i _ hi; simp [slot_val hi]

theorem call_exec (ok : Good ⟨h,flat W⟩) (a : Pairing m W r t) (lo : 2 ≤ m)
    (ih : ∀ c, Child c ⟨h,flat W⟩ → Executes c) :
    ∃ y, Done (.main (copyJ W r t m) (m^m) r.k) y ∧ m ≤ y ∧
      F (backTo (flat W) r.proj t.src.length) m ≤ y := by
  let c := backTo (flat W) r.proj t.src.length
  have rel : Child c ⟨h,flat W⟩ := .ret (mem_flat a.row) a.passes
  have inc := Nat.le_of_lt (self_gt lo)
  have lo' := Nat.le_trans lo inc
  obtain ⟨y,hy,l,g⟩ := ih c rel _ _ (Pairing.position _ _ _ _) (a.copy lo) lo'
  refine ⟨y,by simpa [c,backTo] using hy,
    Nat.le_trans inc (Nat.le_trans (Nat.le_of_lt (self_gt lo')) g),?_⟩
  exact Nat.le_trans (F_mono (ok.inv rel) inc) l

theorem inner_exec (ok : Good ⟨h,flat W⟩) (ih : ∀ c, Child c ⟨h,flat W⟩ → Executes c)
    (hr : r ∈ W) (js : List Nat) (small : ∀ i ∈ js, i < r.src.length)
    (a : Aligned m W) (lo : 2 ≤ m) (le : n ≤ m) :
    ∃ y, Done (.inner W m r (js.map (slot r.src))) y ∧ m ≤ y ∧
      sweep (js.flatMap (visits W r)) n ≤ y := by
  induction js generalizing n m with
  | nil => exact ⟨_,.innerNil,Nat.le_refl _,le⟩
  | cons i js prev =>
    have hi := small i (.head _)
    have tail := fun j p => small j (.tail i p)
    rw [List.map_cons,List.flatMap_cons,sweep_append]
    by_cases e : Fires r (slot r.src i)
    · have ab : Pairing m W r (slot r.src i) := ⟨a,hr,slot_mem hi,e⟩
      obtain ⟨x,c,hx,b⟩ := call_exec ok ab lo ih
      have t : sweep (visits W r i) n ≤ x := by
        unfold visits; split
        · rename_i p
          rw [(eligible_fires a hr p).2] at b
          exact Nat.le_trans (F_mono (ok.inv (.ret (mem_flat hr) p)) le) b
        · exact Nat.le_trans le hx
      obtain ⟨y,u,yk,d⟩ := prev tail (a.weaken hx) (Nat.le_trans lo hx) t
      exact ⟨y,.call e c u,Nat.le_trans hx yk,d⟩
    · have np : ¬Passes r.proj i := fun p => e (eligible_fires a hr p).1
      rw [visits,if_neg np,sweep_nil]
      obtain ⟨y,u,yk,d⟩ := prev tail a lo le
      exact ⟨y,.skip e u,yk,d⟩

theorem row_exec (ok : Good ⟨h,flat W⟩) (ih : ∀ c, Child c ⟨h,flat W⟩ → Executes c)
    (hr : r ∈ W) (a : Aligned m W) (lo : 2 ≤ m) (le : n ≤ m) :
    ∃ y, Done (.inner W m r r.src) y ∧ m ≤ y ∧ sweep (oneRow (flat W) r.proj) n ≤ y := by
  have b := inner_exec ok ih hr (List.range r.src.length) (fun _ p => List.mem_range.mp p) a lo le
  rw [range_table] at b
  unfold oneRow
  rw [J.proj_src,flat_length]
  exact b

theorem rows_exec (ok : Good ⟨h,flat W⟩) (ih : ∀ c, Child c ⟨h,flat W⟩ → Executes c)
    (rs : JT) (sub : ∀ r ∈ rs, r ∈ W)
    (a : Aligned m W) (lo : 2 ≤ m) (le : n ≤ m) :
    ∃ y, Done (.outer W m rs) y ∧ m ≤ y ∧
      sweep ((flat rs).flatMap (oneRow (flat W))) n ≤ y := by
  induction rs generalizing n m with
  | nil => exact ⟨_,.outerNil,Nat.le_refl _,le⟩
  | cons r rs prev =>
    change ∃ y, Done _ y ∧ m ≤ y ∧
      sweep ((r.proj :: flat rs).flatMap (oneRow (flat W))) n ≤ y
    rw [List.flatMap_cons,sweep_append]
    obtain ⟨x,c,hx,b⟩ := row_exec ok ih (sub r (.head _)) a lo le
    obtain ⟨y,u,g,d⟩ := prev (fun t ht => sub t (.tail _ ht))
      (a.weaken hx) (Nat.le_trans lo hx) b
    exact ⟨y,.outerCons c u,Nat.le_trans hx g,d⟩


theorem grow_exec {A : Tab} (ok : Good ⟨k+1,A⟩)
    (ih : ∀ c, Child c ⟨k+1,A⟩ → Executes c) (count : Nat)
    (a : Aligned m W) (lo : 2 ≤ m)
    (atPos : flat W = grow k A i) (le : before k A i n ≤ m) :
    ∃ y, Done (.grow W m k count) y ∧ m ≤ y ∧ before k A (i+count) n ≤ y := by
  induction count generalizing i m W with
  | zero => exact ⟨_,.zero,Nat.le_refl _,le⟩
  | succ count prev =>
    obtain ⟨x,c,b,hx⟩ := ih _ (.lower i) _ _ atPos a lo
    have l := Nat.lt_of_lt_of_le (self_gt lo) hx
    have e : flat (addJ W m k) = grow k A (i+1) := by rw [flat_addJ,atPos,grow]
    have d : before k A (i+1) n ≤ x := by
      rw [before_next]
      exact Nat.le_trans (F_mono (ok.inv (.lower i)) le) b
    obtain ⟨y,t,u,g⟩ := prev (a.add lo l k) (Nat.le_trans lo (Nat.le_of_lt l)) e d
    rw [show i + (count+1) = i+1+count by omega]
    exact ⟨y,.step c t,Nat.le_trans (Nat.le_of_lt l) u,g⟩

theorem before_mono {A : Tab} (ok : Good ⟨k+1,A⟩)
    (le : i ≤ j) (n) : before k A i n ≤ before k A j n := by
  induction le with
  | refl => exact Nat.le_refl _
  | step l h =>
    rw [before_next]
    exact Nat.le_trans h (Nat.le_of_lt (F_lt (ok.inv (.lower _)) _))

theorem after_exec (ok : Good ⟨h,flat W⟩)
    (ih : ∀ c, Child c ⟨h,flat W⟩ → Executes c)
    (a : Aligned m W) (lo : 2 ≤ m) (le : between ⟨h,flat W⟩ n ≤ m) :
    ∃ y, Done (.grow W m (h-1) (m*h)) y ∧ m ≤ y ∧ F ⟨h,flat W⟩ n ≤ y+1 := by
  cases h with
  | zero =>
    rw [Nat.mul_zero,F_eq ok]
    exact ⟨_,.zero,Nat.le_refl _,Nat.succ_le_succ le⟩
  | succ k =>
    obtain ⟨y,t,u,b⟩ := grow_exec ok ih (m*(k+1)) a lo (i:=0) rfl le
    rw [Nat.zero_add] at b
    have e : m ≤ m*(k+1) := by rw [Nat.mul_succ]; omega
    rw [F_eq ok]
    exact ⟨_,t,u,Nat.succ_le_succ (Nat.le_trans (before_mono ok (Nat.le_trans le e) _) b)⟩

/-- Every computation is finite. Its result dominates both the ordinary
    counter and the self-power of the input. -/
theorem executes (ok : Good s) : Executes s := by
  induction ok with
  | intro s g ih =>
    rcases s with ⟨h,A⟩
    intro W m e a lo
    change flat W = A at e; subst A
    have ok : Good ⟨h,flat W⟩ := .intro _ g
    obtain ⟨r,c,hx,b⟩ := rows_exec ok ih W (fun _ p => p) a lo (Nat.le_refl _)
    obtain ⟨x,t,u,l⟩ := after_exec ok ih (a.weaken hx) (Nat.le_trans lo hx) (n:=m) b
    have ml := Nat.le_trans hx u
    exact ⟨_,.main c t,Nat.le_trans l (self_gt (Nat.le_trans lo ml)),self_mono lo ml⟩

theorem starts (h) :
    ∃ y, Done (.main [] 4 h) y ∧ F ⟨h,[]⟩ 4 ≤ y ∧ 4^4 ≤ y :=
  executes (root_good h) [] 4 rfl (.nil 4) (by decide)

def D (h : Nat) := (starts h).choose

theorem D_runs (h) : Done (.main [] 4 h) (D h) := (starts h).choose_spec.1
theorem D_ge (h) : F ⟨h,[]⟩ 4 ≤ D h := (starts h).choose_spec.2.1
theorem D_gt (h) : B h < D h :=
  Nat.lt_of_lt_of_le (F_strict (root_good h) (by decide : 2 < 4)) (D_ge h)


theorem Done.deterministic {t : Task} (a : Done t m) (b : Done t n) : m = n := by
  induction a generalizing n with
  | main _ _ left right =>
    cases b with
    | main h k =>
      cases left h
      cases right k
      rfl
  | outerNil => cases b; rfl
  | outerCons _ _ left right =>
    cases b with
    | outerCons h k => cases left h; exact right k
  | innerNil => cases b; rfl
  | skip no _ rest =>
    cases b with
    | skip _ h => exact rest h
    | call yes _ _ => exact False.elim (no yes)
  | call yes _ _ left right =>
    cases b with
    | skip no _ => exact False.elim (no yes)
    | call _ h k => cases left h; exact right k
  | zero => cases b; rfl
  | step _ _ left right =>
    cases b with
    | step h k => cases left h; exact right k

theorem height_three : 2^2048 < F ⟨3,[]⟩ 4 := by
  have ok := root_good 3
  have e (j n) (l : 1 ≤ n) : 2^n < F (dropTo 2 [] j) n :=
    F_exp (ok.inv (.lower j)) (Nat.le_refl _) l
  have a : 16 ≤ before 2 [] 1 4 :=
    Nat.le_trans (Nat.le_of_lt (e 0 4 (by decide))) (before_one ok 4)
  have b : 2048 ≤ before 2 [] 2 4 := by
    rw [before_next]
    exact Nat.le_trans (by decide : 2048 ≤ 2^16)
      (Nat.le_trans (Nat.le_of_lt (e 1 16 (by decide))) (F_mono (ok.inv (.lower 1)) a))
  exact Nat.lt_trans (e 2 2048 (by decide)) (F_grow ok (by simp) b)

set_option exponentiation.threshold 2048 in
theorem D_four : tower (2^2048) < D 4 := by
  have ok := root_good 4
  have h : 2^2048 ≤ before 3 [] 1 4 :=
    Nat.le_trans (Nat.le_of_lt height_three) (before_one ok 4)
  apply Nat.lt_of_lt_of_le _ (D_ge 4)
  exact Nat.lt_trans (F_tower (ok.inv (.lower 1)) (Nat.le_refl _)
      (Nat.pow_pos (by decide) : 1 ≤ 2^2048)) (F_grow ok (by simp) h)

def iter (f : Nat → Nat) (x : Nat) : Nat → Nat
  | 0 => x
  | n+1 => f (iter f x n)

theorem iter_add (f x m n) : iter f x (m+n) = iter f (iter f x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [←Nat.add_assoc,iter,iter,ih]

theorem iter_shift (f x n) : iter f x (n+1) = iter f (f x) n := by
  rw [Nat.add_comm,iter_add]; rfl

theorem iter_bound {x : Nat} (lt : x < D 4) (j) :
    iter B x j < iter D 4 (j+1) := by
  induction j with
  | zero => exact lt
  | succ j ih => exact Nat.lt_trans (B_strict ih) (D_gt _)

theorem integer_bound : iter B (tower (2^2048)) 255 < iter D 4 256 := iter_bound D_four 255

end
end BBZ
