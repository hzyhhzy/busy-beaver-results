import Diagonal

/-! An independent lower comparison at the *same* argument.
    Three applications of the function at the cut before a node pay
    for its returns, growth and final increment, respectively. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section

def Active (g : NFun) := ∀ x, 3 ≤ x → x < g x

variable {g : NFun} {s : Node} {n i j : Nat}
theorem Active.atLeast (p : Active g) (h : 3 ≤ n) (i) : n ≤ iter g n i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => exact Nat.le_trans ih (Nat.le_of_lt (p _ (Nat.le_trans h ih)))
theorem Active.more (p : Active g) (h : 3 ≤ n) (l : i ≤ j) :
    iter g n i ≤ iter g n j := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le l
  rw [iter_add]
  exact p.atLeast (Nat.le_trans h (p.atLeast h i)) d

def Pays (s : Node) := ∀ g, Active g → Active (transform s g) ∧
  ∀ n, 3 ≤ n → F s (g n) ≤ transform s g n

theorem list_pays {xs : List Node} (ok : ∀ s ∈ xs, Good s)
    (h : ∀ s ∈ xs, Pays s) (a : Active g) :
    Active (fold xs g) ∧ ∀ n, 3 ≤ n → ∀ i, i ≤ g n → sweep xs i ≤ fold xs g n := by
  induction xs generalizing g with
  | nil => exact ⟨a,fun _ _ _ e => e⟩
  | cons s xs ih =>
    obtain ⟨as,b⟩ := h s (.head _) g a
    obtain ⟨u,v⟩ := ih (fun t p => ok t (.tail _ p)) (fun t p => h t (.tail _ p)) as
    exact ⟨u,fun n hn i l => v n hn _ (Nat.le_trans (F_mono (ok _ (.head _)) l) (b n hn))⟩

theorem pays_state (ok : Good s) : Pays s := by
  induction ok with
  | intro s desc ih =>
    have ok : Good s := .intro _ desc
    intro g a
    let r := fold (returns s.tab) g
    obtain ⟨pr,br⟩ := list_pays (xs:=returns s.tab) (fun _ p => desc _ (ret_rel p))
      (fun _ p => ih _ (ret_rel p)) a
    let b : NFun := fun x => fold (shoots s x) r x
    have stage (m : Nat) := list_pays (xs:=shoots s m)
      (fun _ p => desc _ (grow_rel p)) (fun _ p => ih _ (grow_rel p)) pr
    have pb : Active b := fun x h => (stage x).1 x h
    have eq (m) : transform s g m = iter b m m := by
      simp only [transform_eq ok,kids,fold_append,b,r]
    constructor
    · intro n h
      rw [eq]
      exact Nat.lt_of_lt_of_le (pb n h) (pb.more h (by omega : 1 ≤ n))
    intro n hn
    have one : between s (g n) ≤ b n := by
      have l : r n ≤ sweep (shoots s n) (r n) :=
        sweep_ge (fun _ p => desc _ (grow_rel p)) _
      exact Nat.le_trans (br n hn _ (Nat.le_refl _)) (Nat.le_trans l
        ((stage n).2 n hn _ (Nat.le_refl _)))
    let y := b n
    let v := between s (g n)
    have hy : 3 ≤ y := Nat.le_trans hn (Nat.le_of_lt (pb _ hn))
    have two : sweep (shoots s v) v ≤ b y := by
      obtain ⟨extra,e⟩ := shoots_add s one
      have d : ∀ z ∈ extra, Good z := by
        intro z l
        apply desc
        apply grow_rel (n:=y)
        unfold y; rw [e]; exact List.mem_append_right _ l
      have lo : v ≤ r y := Nat.le_trans one (Nat.le_of_lt (pr y hy))
      apply Nat.le_trans _ ((stage y).2 y hy v lo)
      unfold y v
      rw [e,sweep_append]
      exact sweep_ge d _
    rw [F_eq ok,eq]
    apply Nat.le_trans _ (pb.more hn hn)
    exact Nat.lt_of_le_of_lt two (pb _ (Nat.le_trans hy (Nat.le_of_lt (pb _ hy))))

theorem counter_lt_limit (hn : 3 ≤ n) : B n < limitFunction n := by
  have gt : 2 < Nat.succ n := by omega
  exact Nat.lt_of_lt_of_le (F_strict (root_good n) gt)
    ((pays_state (root_good n) Nat.succ (fun _ _ => Nat.lt_succ_self _)).2 _ hn)

theorem above_finite_orders {f : NFun} (h : ProvablyTotal f) :
    ∃ m, ∀ i ≥ m, f i < limitFunction i := by
  obtain ⟨m,r⟩ := finite_domination h
  exact ⟨m+3,fun i hi => Nat.lt_trans (r i (by omega)) (counter_lt_limit (by omega))⟩

theorem not_provable : ¬ ProvablyTotal limitFunction := by
  intro h
  obtain ⟨m,p⟩ := above_finite_orders h
  exact Nat.lt_irrefl _ (p m (Nat.le_refl _))

end
end BBZ.Fast
