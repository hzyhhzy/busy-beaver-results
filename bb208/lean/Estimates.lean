import Counting

/-! Monotone counters, accounting for individual child calls, and tower bounds. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
variable {s z : Node} {A : Tab} {h i j m n : Nat} {xs ys : List Node}

def Increases (s : Node) :=
  (∀ m, m < F s m) ∧ ∀ {i j}, i < j → F s i < F s j

theorem sweep_inc (hi : ∀ y ∈ xs, Increases y) (m) : m ≤ sweep xs m := by
  induction xs generalizing m with
  | nil => exact Nat.le_refl _
  | cons a xs ih =>
    exact Nat.le_trans (Nat.le_of_lt ((hi a (.head _)).1 m)) (ih (fun y hy => hi y (.tail _ hy)) _)

theorem sweep_str (hi : ∀ y ∈ xs, Increases y) (lt : m < n) :
    sweep xs m < sweep xs n := by
  induction xs generalizing m n with
  | nil => exact lt
  | cons a xs ih =>
    exact ih (fun y hy => hi y (.tail _ hy)) ((hi a (.head _)).2 lt)

theorem shoots_add (s : Node) (le : m ≤ n) :
    ∃ l, shoots s n = shoots s m ++ l := by
  rcases s with ⟨(_|k),A⟩
  · exact ⟨[],rfl⟩
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le le
    simp only [shoots,List.range_add,List.map_append]
    exact ⟨_,rfl⟩

theorem F_growth (ok : Good s) : Increases s := by
  induction ok with
  | intro s a ih =>
    have ok : Good s := .intro s a
    have R : ∀ y ∈ returns s.tab, Increases y := fun y p => ih y (ret_rel p)
    have G (t) : ∀ y ∈ shoots s t, Increases y := fun y p => ih y (grow_rel p)
    constructor
    · intro x
      rw [F_eq ok]
      exact Nat.lt_succ_of_le (Nat.le_trans (sweep_inc R x) (sweep_inc (G _) _))
    · intro x y e
      have lt : between s x < between s y := sweep_str R e
      obtain ⟨l,eq⟩ := shoots_add s (Nat.le_of_lt lt)
      have pl : ∀ z ∈ l, Increases z := by
        intro z hz
        apply G (between s y)
        rw [eq]
        exact List.mem_append_right _ hz
      rw [F_eq ok,F_eq ok y,eq,sweep_append]
      exact Nat.succ_lt_succ (Nat.lt_of_lt_of_le (sweep_str (G _) lt) (sweep_inc pl _))

theorem F_lt (ok : Good s) (n) : n < F s n := (F_growth ok).1 n
theorem F_strict (ok : Good s) (lt : m < n) : F s m < F s n := (F_growth ok).2 lt
theorem F_mono (ok : Good s) (le : m ≤ n) : F s m ≤ F s n := by
  rcases Nat.eq_or_lt_of_le le with e|l
  · exact e ▸ Nat.le_refl _
  · exact Nat.le_of_lt (F_strict ok l)

theorem sweep_ge (a : ∀ y ∈ xs, Good y) (n) : n ≤ sweep xs n :=
  sweep_inc (fun y p => F_growth (a y p)) _
theorem sweep_bound (a : ∀ y ∈ xs, Good y) (hz : z ∈ xs) (n) :
    F z n ≤ sweep xs n := by
  induction xs generalizing n with
  | nil => cases hz
  | cons x xs ih =>
    have ax := a x (.head _)
    have b : ∀ y ∈ xs, Good y := fun y p => a y (.tail _ p)
    rcases List.mem_cons.mp hz with e|p
    · subst x; exact sweep_ge b _
    · exact Nat.le_trans (F_mono (b z p) (Nat.le_of_lt (F_lt ax n))) (ih b p _)

theorem between_ge (ok : Good s) (n) : n ≤ between s n :=
  sweep_ge (fun _ p => ok.inv (ret_rel p)) n

theorem between_lt (ok : Good s) (n) : between s n < F s n := by
  rw [F_eq ok]
  exact Nat.lt_succ_of_le (sweep_ge (fun _ p => ok.inv (grow_rel p)) _)

theorem F_ret (ok : Good s) (hz : z ∈ returns s.tab) (n) : F z n < F s n :=
  Nat.lt_of_le_of_lt (sweep_bound (fun _ p => ok.inv (ret_rel p)) hz n) (between_lt ok n)

theorem shoots_succ (h A i) :
    shoots ⟨h+1,A⟩ (i+1) = shoots ⟨h+1,A⟩ i ++ [dropTo h A i] := by
  simp [shoots,List.range_succ]

def before (h : Nat) (A : Tab) (i n : Nat) :=
  sweep (shoots ⟨h+1,A⟩ i) (between ⟨h+1,A⟩ n)
@[simp] theorem before_zero (h A n) : before h A 0 n = between ⟨h+1,A⟩ n := rfl
theorem before_next (h A i n) :
    before h A (i+1) n = F (dropTo h A i) (before h A i n) := by
  unfold before
  rw [shoots_succ,sweep_append]; rfl

theorem before_ge (ok : Good ⟨h+1,A⟩) (i n) : n ≤ before h A i n :=
  Nat.le_trans (between_ge ok n) (sweep_ge (fun _ p => ok.inv (grow_rel p)) _)

theorem F_grow (ok : Good ⟨h+1,A⟩) (hj : j < between ⟨h+1,A⟩ n)
    (le : m ≤ before h A j n) : F (dropTo h A j) m < F ⟨h+1,A⟩ n := by
  obtain ⟨l,eq⟩ := shoots_add ⟨h+1,A⟩ hj
  have a : ∀ z ∈ l, Good z := by
    intro z hz
    apply ok.inv
    apply grow_rel (n:=between ⟨h+1,A⟩ n)
    rw [eq]; exact List.mem_append_right _ hz
  rw [F_eq ok,eq,sweep_append]
  apply Nat.lt_succ_of_le
  apply Nat.le_trans _ (sweep_ge a _)
  change _ ≤ before h A (j+1) n
  rw [before_next]
  exact F_mono (ok.inv (.lower j)) le


theorem before_add (ok : Good ⟨h+1,A⟩) (i n) :
    n+i ≤ before h A i n := by
  induction i with
  | zero => exact between_ge ok n
  | succ i ih =>
    rw [before_next]
    exact Nat.le_trans (Nat.succ_le_succ ih) (F_lt (ok.inv (.lower i)) _)

theorem F_pos (ok : Good s) (hs : 0 < s.ht) (n) :
    n+n < F s n := by
  rcases s with ⟨(_|h),A⟩
  · cases hs
  rw [F_eq ok]
  exact Nat.lt_succ_of_le (Nat.le_trans (Nat.add_le_add_left (between_ge ok n) n)
    (before_add ok (between ⟨h+1,A⟩ n) n))

theorem before_pow (ok : Good ⟨h+1,A⟩) (hh : 0 < h) (i) (hn : 1 ≤ n) :
    2^i ≤ before h A i n := by
  induction i with
  | zero => exact Nat.le_trans hn (before_ge ok 0 n)
  | succ i ih =>
    rw [before_next,Nat.pow_succ,Nat.mul_two]
    exact Nat.le_trans (Nat.add_le_add ih ih)
      (Nat.le_of_lt (F_pos (ok.inv (.lower i)) hh _))

theorem F_exp (ok : Good s) (hs : 2 ≤ s.ht) (hn : 1 ≤ n) : 2^n < F s n := by
  rcases s with ⟨(_|h),A⟩
  · cases hs
  rw [F_eq ok]
  apply Nat.lt_succ_of_le
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide) (between_ge ok n))
    (before_pow ok (Nat.le_of_succ_le_succ hs) _ hn)

def tower : Nat → Nat
  | 0 => 1
  | n+1 => 2^(tower n)

theorem before_tower (ok : Good ⟨h+1,A⟩) (hh : 2 ≤ h) (i) (hn : 1 ≤ n) :
    tower i ≤ before h A i n := by
  induction i with
  | zero => exact Nat.le_trans hn (before_ge ok 0 n)
  | succ i ih =>
    rw [before_next,tower]
    exact Nat.le_trans (Nat.pow_le_pow_right (by decide) ih)
      (Nat.le_of_lt (F_exp (ok.inv (.lower i)) hh (Nat.le_trans hn (before_ge ok i n))))

theorem tower_gt (n) : n < tower n := by
  induction n with
  | zero => exact Nat.zero_lt_succ _
  | succ n ih =>
    rw [tower]
    exact Nat.lt_of_le_of_lt ih (Nat.lt_two_pow_self)

theorem tower_mono (le : i ≤ j) : tower i ≤ tower j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (Nat.lt_two_pow_self))

theorem F_tower (ok : Good s) (hs : 3 ≤ s.ht) (hn : 1 ≤ n) : tower n < F s n := by
  rcases s with ⟨(_|h),A⟩
  · cases hs
  rw [F_eq ok]
  exact Nat.lt_succ_of_le (Nat.le_trans (tower_mono (between_ge ok n))
    (before_tower ok (Nat.le_of_succ_le_succ hs) _ hn))

theorem before_one (ok : Good ⟨h+1,A⟩) (n) : F ⟨h,A⟩ n ≤ before h A 1 n := by
  rw [before_next,before_zero]
  exact F_mono (ok.inv (.lower 0)) (between_ge ok n)

theorem B_next (h) : B h < B (h+1) :=
  F_grow (root_good (h+1)) (j:=0) (n:=2) (by simp) (by simp)
theorem B_ge (h) : h+3 ≤ B h := by
  induction h with
  | zero => exact F_lt (root_good 0) 2
  | succ h ih => exact Nat.lt_of_le_of_lt ih (B_next h)

theorem B_mono (le : i ≤ j) : B i ≤ B j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (B_next _))

theorem B_strict (lt : i < j) : B i < B j :=
  Nat.lt_of_lt_of_le (B_next i) (B_mono lt)

theorem B_tower (hh : 3 ≤ h) : tower (B h) < B (h+1) := by
  have ok := root_good (h+1)
  have hn : 1 ≤ B h := Nat.le_trans (by omega : 1 ≤ h+3) (B_ge h)
  exact Nat.lt_trans (F_tower (ok.inv (.lower 1)) hh hn)
    (F_grow ok (j:=1) (n:=2) (by simp) (before_one ok 2))

end
end BBZ
