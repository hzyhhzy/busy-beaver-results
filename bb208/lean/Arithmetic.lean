import Language
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ctx wk Cap)
open FiniteTypes.Lev
variable {g : Ctx} {Γ : Hyps g}
open Tm

/-- Equational arithmetic with the Peano recursion equations. The extra
    operations are truncated subtraction, power, and Euclidean division. -/
inductive Eqn (Γ : Hyps g) : Tm g → Tm g → Prop where
  | hyp {x y} : Form.ar (.eq x y) ∈ Γ → Eqn Γ x y
  | notNe {x y} : (Form.ar (.ne x y)).neg ∈ Γ → Eqn Γ x y
  | ge {x y} : (Form.ar (.lt x y)).neg ∈ Γ → Eqn Γ (bin .sub y x) zero
  | refl (x : Tm g) : Eqn Γ x x
  | sym {x y} : Eqn Γ x y → Eqn Γ y x
  | trans {x y z} : Eqn Γ x y → Eqn Γ y z → Eqn Γ x z
  | step {x y} : Eqn Γ x y → Eqn Γ (succ x) (succ y)
  | inj {x y} : Eqn Γ (succ x) (succ y) → Eqn Γ x y
  | congr (o : Op) {x y u v} : Eqn Γ x y → Eqn Γ u v → Eqn Γ (bin o x u) (bin o y v)
  | addZ (x : Tm g) : Eqn Γ (bin .add x zero) x
  | addS (x y : Tm g) : Eqn Γ (bin .add x (succ y)) (succ (bin .add x y))
  | mulZ (x : Tm g) : Eqn Γ (bin .mul x zero) zero
  | mulS (x y : Tm g) : Eqn Γ (bin .mul x (succ y)) (bin .add (bin .mul x y) x)
  | powZ (x : Tm g) : Eqn Γ (bin .pow x zero) (succ zero)
  | powS (x y : Tm g) : Eqn Γ (bin .pow x (succ y)) (bin .mul (bin .pow x y) x)
  | subZ (x : Tm g) : Eqn Γ (bin .sub x zero) x
  | zSub (x : Tm g) : Eqn Γ (bin .sub zero x) zero
  | subS (x y : Tm g) : Eqn Γ (bin .sub (succ x) (succ y)) (bin .sub x y)
  | divZ (x : Tm g) : Eqn Γ (bin .div x zero) zero
  | modZ (x : Tm g) : Eqn Γ (bin .mod x zero) x
  | division (x y : Tm g) :
      Eqn Γ (bin .add (bin .mod x y) (bin .mul y (bin .div x y))) x
  | remainder (x y : Tm g) :
      Eqn Γ (bin .sub (bin .mod x (succ y)) y) zero

inductive Conflict (Γ : Hyps g) : Prop where
  | impossible (x : Tm g) : Eqn Γ (succ x) zero → Conflict Γ
  | diff {x y} : Form.ar (.ne x y) ∈ Γ → Eqn Γ x y → Conflict Γ
  | deny {x y} : (Form.ar (.eq x y)).neg ∈ Γ → Eqn Γ x y → Conflict Γ
  | lt {x y} : Form.ar (.lt x y) ∈ Γ → Eqn Γ (bin .sub y x) zero → Conflict Γ

def Evaluates (Γ : Hyps g) (e : VN g → Nat) :=
  (∀ a, Form.ar a ∈ Γ → a.val e) ∧ (∀ a, (Form.ar a).neg ∈ Γ → ¬ a.val e)

theorem Eqn.valid {e : VN g → Nat} {a b : Tm g} (h : Eqn Γ a b) (t : Evaluates Γ e) :
    a.val e = b.val e := by
  induction h with
  | hyp i => exact t.1 _ i
  | notNe i => exact Classical.byContradiction (t.2 _ i)
  | ge i => exact Nat.sub_eq_zero_of_le (Nat.not_lt.mp (t.2 _ i))
  | refl => rfl
  | sym _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b
  | step _ ih => exact congrArg Nat.succ ih
  | inj _ ih => exact Nat.succ.inj ih
  | congr o _ _ a b => simp only [Tm.val,a,b]
  | addZ | addS | mulZ | mulS | powZ | powS | subZ => rfl
  | subS => exact Nat.succ_sub_succ_eq_sub ..
  | zSub => exact Nat.zero_sub _
  | divZ => exact Nat.div_zero _
  | modZ => exact Nat.mod_zero _
  | division => exact Nat.mod_add_div _ _
  | remainder => exact Nat.sub_eq_zero_of_le (Nat.le_of_lt_succ (Nat.mod_lt _ (Nat.succ_pos _)))

theorem conflict {e : VN g → Nat} (h : Conflict Γ) (t : Evaluates Γ e) : False := by
  cases h with
  | impossible _ u => exact Nat.succ_ne_zero _ (u.valid t)
  | diff i u => exact t.1 _ i (u.valid t)
  | deny i u => exact t.2 _ i (u.valid t)
  | lt i u => exact Nat.not_le_of_lt (t.1 _ i) (Nat.le_of_sub_eq_zero (u.valid t))

def boost (x : Cap g) := Cap.exp (.exp (.exp (.more (.more x))))
def limit : Tm g → Cap g
  | .v i => .var i
  | .zero => .zero
  | .succ t => .more (limit t)
  | .bin _ x y => boost (.join (limit x) (limit y))

theorem lim_op (o : Op) {x y z : Nat} (a : x ≤ z) (b : y ≤ z) :
    o.run x y ≤ 2^(2^(2^(z+1+1))) := by
  have lo : z < 2^z := Nat.lt_two_pow_self
  have e : z+z ≤ 2^(z+1+1) := by rw [Nat.pow_succ,Nat.pow_succ];omega
  have k := Nat.pow_le_pow_right (by decide : 0 < 2) e
  have k' : 2^(z+z) < 2^(2^(2^(z+1+1))) := Nat.lt_of_le_of_lt k Nat.lt_two_pow_self
  have q : z+z < 2^(z+z) := Nat.lt_two_pow_self
  have xy : x*y ≤ 2^(z+z) := by
    rw [Nat.pow_add];exact Nat.mul_le_mul (by omega) (by omega)
  cases o with
  | add => change x+y ≤ _;omega
  | sub => change x-y ≤ _;omega
  | mul => exact Nat.le_trans xy (Nat.le_of_lt k')
  | div => exact Nat.le_trans (Nat.div_le_self _ _) (by omega)
  | mod => exact Nat.le_trans (Nat.mod_le _ _) (by omega)
  | pow =>
    change x^y ≤ _
    apply Nat.le_trans (Nat.pow_le_pow_left (Nat.le_of_lt (Nat.lt_two_pow_self (n:=x))) y)
    rw [←Nat.pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_trans xy k)

theorem lim_val (a : Tm g) (e) : a.val e ≤ (limit a).val e := by
  induction a with
  | v | zero => exact Nat.le_refl _
  | succ _ u => exact Nat.succ_le_succ u
  | bin o _ _ u v =>
    exact lim_op o (Nat.le_trans u (Nat.le_max_left ..)) (Nat.le_trans v (Nat.le_max_right ..))

def value (t : Tm g) : Form (n::g) := .ar (.eq (.v .z) (t.ren (wk n)))

theorem num_total (t : Tm g) :
    FiniteTypes.Total (limit t) (Test.eq (v .z) (t.ren (wk n))).val := by
  intro e
  exact ⟨t.val e,lim_val t e,(t.ren_val (wk n) (FiniteTypes.assign e (t.val e))).symm⟩
end ZOmega
