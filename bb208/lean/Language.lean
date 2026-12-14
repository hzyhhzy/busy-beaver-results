import Extensional
/-! Finitary, extensional finite-order arithmetic with an explicit first-order
    language. The only common syntax with the upper calculus is its indices. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ren Ctx wk lift plug keepArg)
open FiniteTypes.Lev
variable {g h : Ctx} {k i : Lev}

inductive Op where
  | add | sub | mul | pow | div | mod

def Op.run : Op → Nat → Nat → Nat
  | .add => Nat.add
  | .sub => Nat.sub
  | .mul => Nat.mul
  | .pow => Nat.pow
  | .div => Nat.div
  | .mod => Nat.mod

inductive Tm (g : Ctx) where
  | v (i : VN g)
  | zero
  | succ (a : Tm g)
  | bin (o : Op) (a b : Tm g)

def Tm.ren (ρ : Ren g h) : Tm g → Tm h
  | .v i => .v (ρ i)
  | .zero => .zero
  | .succ a => .succ (a.ren ρ)
  | .bin o a b => .bin o (a.ren ρ) (b.ren ρ)

def Tm.val (e : VN g → Nat) : Tm g → Nat
  | .v i => e i
  | .zero => 0
  | .succ a => a.val e + 1
  | .bin o a b => o.run (a.val e) (b.val e)
theorem Tm.ren_val (t : Tm g) (ρ : Ren g h) (e : VN h → Nat) :
    (t.ren ρ).val e = t.val (fun i => e (ρ i)) := by
  induction t <;> simp_all only [Tm.ren,Tm.val]

inductive Test (g : Ctx) where
  | eq (x y : Tm g)
  | ne (x y : Tm g)
  | lt (x y : Tm g)
def Test.ren (ρ : Ren g h) : Test g → Test h
  | .eq x y => .eq (x.ren ρ) (y.ren ρ)
  | .ne x y => .ne (x.ren ρ) (y.ren ρ)
  | .lt x y => .lt (x.ren ρ) (y.ren ρ)
def Test.val : Test g → FiniteTypes.Numeric g
  | .eq x y,e => x.val e = y.val e
  | .ne x y,e => x.val e ≠ y.val e
  | .lt x y,e => x.val e < y.val e

inductive Form : Ctx → Type where
  | ar {g : Ctx} (a : Test g) : Form g
  | mem {g : Ctx} {i : Lev} (x : V g (pwr i)) (u : V g i) : Form g
  | neg {g : Ctx} (u : Form g) : Form g
  | conj {g : Ctx} (u v : Form g) : Form g
  | ex {g : Ctx} (k : Lev) (u : Form (k::g)) : Form g

namespace Form
def ren : {g h : Ctx} → Ren g h → Form g → Form h
  | _, _, ρ, .ar a => .ar (a.ren ρ)
  | _, _, ρ, .mem x i => .mem (ρ x) (ρ i)
  | _, _, ρ, .neg u => .neg (ren ρ u)
  | _, _, ρ, .conj a b => .conj (ren ρ a) (ren ρ b)
  | _, _, ρ, .ex k u => .ex k (ren (lift k ρ) u)
def up (k : Lev) (a : Form g) := a.ren (wk k)
def atV (a : Form (k::g)) (x : V g k) := a.ren (plug x)
def all (k : Lev) (a : Form (k::g)) : Form g := .neg (.ex k (.neg a))
def imp (a b : Form g) : Form g := .neg (.conj a (.neg b))
def iffF (a b : Form g) : Form g := .conj (imp a b) (imp b a)
end Form

abbrev Hyps (g : Ctx) := List (Form g)
def more (k : Lev) (Γ : Hyps g) : Hyps (k::g) := Γ.map (Form.up k)

def zeroF (x : VN g) : Form g := .ar (.eq (.v x) .zero)
def succF (x y : VN g) : Form g := .ar (.eq (.v y) (.succ (.v x)))
def eqF (x y : VN g) : Form g := .ar (.eq (.v x) (.v y))
def same {k : Lev} (x y : V g (pwr k)) : Form g :=
  .all k (.iffF (.mem (.s x) .z) (.mem (.s y) .z))
def setDef {k : Lev} (a : Form (k::g)) : Form (pwr k::g) :=
  .all k (.iffF (.mem (.s .z) .z) (a.ren (keepArg k (pwr k))))


def compile : {g : Ctx} → Form g → FiniteTypes.Form g
  | _, .ar a => .ar a.val
  | _, .mem x i => .mem x i
  | _, .neg a => .neg (compile a)
  | _, .conj a b => .conj (compile a) (compile b)
  | _, .ex k a => .ex k (compile a)

theorem rename (a : Form g) (ρ : Ren g h) :
    compile (a.ren ρ) = (compile a).ren ρ := by
  induction a generalizing h with
  | ar a => rw [Form.ren,compile,compile,FiniteTypes.Form.ren]
            apply congrArg FiniteTypes.Form.ar
            funext e
            cases a <;> simp only [Test.ren,Test.val,Tm.ren_val]
  | mem => rfl
  | neg a ih => rw [Form.ren,compile,ih,compile,FiniteTypes.Form.ren]
  | conj a b u v => rw [Form.ren,compile,u,v,compile,FiniteTypes.Form.ren]
  | ex k a ih => rw [Form.ren,compile,ih,compile,FiniteTypes.Form.ren]

theorem compile_more (Γ : Hyps g) (k) :
    (more k Γ).map compile = FiniteTypes.more k (Γ.map compile) := by
  simp only [more,FiniteTypes.more,List.map_map,Function.comp_def,Form.up,FiniteTypes.Form.up,rename]

end ZOmega
