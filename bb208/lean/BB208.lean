import Lower
import Equations

/-! Entry point. All numbers below refer to the same blank-tape
    computation of the 208-state program in Machine.lean. -/
set_option autoImplicit false
namespace BBZ
open Fast
noncomputable section

/-- The published fast-growing bound. The hierarchy and the
    fundamental sequences are specified in Hierarchy and Equations. -/
theorem bb208 : successorFunction 255 < Binary.BB 208 := Fast.bb208

/-- The function being iterated is strictly above all provably total
    numerical programs in the specified finite-order calculus. -/
theorem dominance (f : Nat → Nat) (total : ProvablyTotal f) :
    ∃ m, ∀ n ≥ m, f n < limitFunction n := above_finite_orders total

theorem comparison (n : Nat) (h : 3 ≤ n) :
    B n < limitFunction n ∧ limitFunction n < B (16*n+19) := by
  have e : cost n + 3 = 16*n+19 := by unfold cost; omega
  exact ⟨counter_lt_limit h,e ▸ direct n⟩

set_option exponentiation.threshold 2048 in
/-- The integer driver performs 256 iterations; the first supplies
    the initial tower. This version simultaneously gives the advertised
    255 and every starting argument from 8 through 2^2048. -/
theorem machine :
    ∃ steps, Binary.Halts 208 Binary.code steps ∧
      iter D 4 256 < steps ∧ steps ≤ Binary.BB 208 ∧
      iter B (tower (2^2048)) 255 < iter D 4 256 ∧
      ∀ n, 8 ≤ n → n ≤ 2^2048 →
        tower (iter limitFunction n 255) ≤ iter B (tower (2^2048)) 255 := by
  obtain ⟨t,l,h⟩ := Printer.blank_halts
  exact ⟨t,h,l,Binary.BB_ge Binary.code_fits h,integer_bound,
    fun _ low high => keepTower low (tower_mono high) _⟩

set_option exponentiation.threshold 2048 in
theorem large_input :
    tower (iter limitFunction (2^2048) 255) < Binary.BB 208 := by
  obtain ⟨t,_,a,b,c,d⟩ := machine
  have h : 8 ≤ 2^2048 :=
    Nat.le_trans (by decide : 8 ≤ 2048) (Nat.le_of_lt Nat.lt_two_pow_self)
  exact Nat.lt_of_le_of_lt (d _ h (Nat.le_refl _))
    (Nat.lt_trans c (Nat.lt_of_lt_of_le a b))

end
end BBZ

#print axioms BBZ.Binary.code_checked
#print axioms BBZ.Printer.emitted_bits
#print axioms BBZ.root_good
#print axioms BBZ.Printer.blank_halts
#print axioms BBZ.machine
#print axioms BBZ.bb208
#print axioms BBZ.large_input
#print axioms BBZ.comparison
#print axioms BBZ.dominance
#print axioms BBZ.Fast.not_provable
#print axioms BBZ.Paths.hierarchy
#print axioms BBZ.Paths.bounded_embedding
