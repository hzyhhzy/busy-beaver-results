import Funding
import Boot
import FiniteProofs

/-! The exact 255-fold comparison. We use the ordinal convention
    F_{a+1}(n) = (F_a)^[n](n). The limit and its fundamental sequences
    are implemented directly by the ordered call trees in Hierarchy. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section

def Inflation (g : NFun) := ∀ i, i ≤ g i

theorem iter_inflates {g : NFun} (e : Inflation g) (i m) : i ≤ iter g i m := by
  induction m with
  | zero => exact Nat.le_refl _
  | succ _ ih => exact Nat.le_trans ih (e _)

theorem fold_inflates {xs : List Node}
    (step : ∀ s ∈ xs, ∀ g, Inflation g → Inflation (transform s g))
    (g : NFun) (e : Inflation g) : Inflation (fold xs g) := by
  induction xs generalizing g with
  | nil => exact e
  | cons s xs ih =>
    exact ih (fun t ht => step t (.tail _ ht)) _ (step s (.head _) g e)

theorem transform_inflates {s : Node} (ok : Good s) :
    ∀ g, Inflation g → Inflation (transform s g) := by
  induction ok with
  | intro s h ih =>
    intro g e i
    rw [transform_eq (.intro s h)]
    apply iter_inflates
    intro j
    exact fold_inflates (xs:=kids s j) (fun y p => ih y (isChild p)) _ e j

theorem limit_inflates : Inflation limitFunction := fun i =>
  transform_inflates (root_good i) Nat.succ Nat.le_succ i

theorem linear_margin {n : Nat} (hn : 8 ≤ n) : cost n + 4 ≤ tower n := by
  have p : cost n+4 ≤ 2^n := by
    induction hn with
    | refl => decide
    | @step n _ ih =>
      rw [Nat.pow_succ,cost_next]
      have := cost_pos n
      omega
  cases n with
  | zero => cases hn
  | succ n =>
    rw [tower]
    exact Nat.le_trans p (Nat.pow_le_pow_right (by decide) (tower_gt n))

theorem pays {n : Nat} (hn : 8 ≤ n) : tower (limitFunction n) < B (tower n) :=
  Nat.lt_of_le_of_lt (tower_mono (Nat.le_of_lt (direct n)))
    (Nat.lt_of_lt_of_le (B_tower (h:=cost n+3) (by omega)) (B_mono (linear_margin hn)))

theorem keepTower {n x : Nat} (hn : 8 ≤ n) (le : tower n ≤ x) (k : Nat) :
    tower (iter limitFunction n k) ≤ iter B x k := by
  induction k with
  | zero => exact le
  | succ k ih =>
    have low := Nat.le_trans hn (iter_inflates limit_inflates n k)
    exact Nat.le_trans (Nat.le_of_lt (pays low)) (B_mono ih)

set_option exponentiation.threshold 2048 in
theorem compare (k) :
    iter limitFunction 255 k < iter B (tower (2^2048)) k := by
  have h : 255 ≤ 2^2048 := Nat.le_trans (by decide : 255 ≤ 2048) (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.lt_of_lt_of_le (tower_gt _) (keepTower (by decide : 8 ≤ 255) (tower_mono h) k)

/-- The explicit fast-growing hierarchy lower bound on binary Busy Beaver. -/
theorem bb208 : successorFunction 255 < Binary.BB 208 :=
  Nat.lt_trans (compare 255) Printer.bb_bound

theorem quantitative : iter limitFunction 255 255 < Binary.BB 208 := bb208

end
end BBZ.Fast
