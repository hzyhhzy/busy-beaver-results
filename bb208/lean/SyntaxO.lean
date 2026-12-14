import Std

/-! A relational tableau calculus. Variables are intrinsically sorted de Bruijn
    indices. A branch is a finite list of assertions, all taken positively.
    Negation is a formula constructor. -/
set_option autoImplicit false
namespace FiniteTypes

inductive Lev where
  | n | pwr (i : Lev)
  deriving DecidableEq
open Lev
abbrev Ctx := List Lev
inductive V : Ctx → Lev → Type where
  | z {k g} : V (k::g) k
  | s {k g j} (i : V g k) : V (j::g) k

abbrev Ren (g h : Ctx) := ∀ {k}, V g k → V h k
abbrev VN (g : Ctx) := V g n
variable {g h l : Ctx} {k i : Lev}

def wk (k : Lev) : Ren g (k::g) := fun v => .s v
def lift (k : Lev) (ρ : Ren g h) : Ren (k::g) (k::h)
  | _, .z => .z
  | _, .s v => .s (ρ v)
def plug (x : V g k) : Ren (k::g) g
  | _, .z => x
  | _, .s v => v

/-- The numerical diagram is a parameter. In particular one may take a
    conservative expansion by bounded arithmetic tests on number variables.
    Neither set arguments nor set membership occur in a numerical leaf. -/
abbrev Numeric (g : Ctx) := (VN g → Nat) → Prop

def assign (e : VN g → Nat) (x : Nat) : VN (n::g) → Nat
  | .z => x
  | .s i => e i

inductive Cap (g : Ctx) where
  | zero
  | var (i : VN g)
  | more (c : Cap g)
  | exp (c : Cap g)
  | join (a b : Cap g)
def Cap.val : Cap g → (VN g → Nat) → Nat
  | .zero, _ => 0
  | .var i, e => e i
  | .more a, e => a.val e + 1
  | .exp a, e => 2^a.val e
  | .join a b, e => max (a.val e) (b.val e)
def Total (b : Cap g) (a : Numeric (n::g)) : Prop :=
  ∀ e, ∃ x ≤ b.val e, a (assign e x)

inductive Form : Ctx → Type where
  | ar {g : Ctx} (a : Numeric g) : Form g
  | mem {g : Ctx} {i : Lev} (x : V g (pwr i)) (u : V g i) : Form g
  | neg {g : Ctx} (u : Form g) : Form g
  | conj {g : Ctx} (u v : Form g) : Form g
  | ex {g : Ctx} (k : Lev) (u : Form (k::g)) : Form g

namespace Form
def ren : {g h : Ctx} → Ren g h → Form g → Form h
  | _, _, ρ, .ar a => .ar fun v => a (fun i => v (ρ i))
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
def keepArg (k i : Lev) : Ren (k::g) (k::i::g) := lift k (wk i)
def zeroF (x : VN g) : Form g := .ar fun v => v x = 0
def succF (x y : VN g) : Form g := .ar fun v => v y = v x + 1
def eqF (x y : VN g) : Form g := .ar fun v => v x = v y
def bound (R : Nat → Nat → Prop) : Form [] :=
  .all n (.ex n (.ar fun v => R (v (.s .z)) (v .z)))

def setDef {k : Lev} (a : Form (k::g)) : Form (pwr k::g) :=
  .all k (.iffF (.mem (.s .z) .z) (a.ren (keepArg k (pwr k))))

/-- Explicit ordinary numerical variables, including witnesses to a
    predecessor when it exists. -/
def predF (x : VN g) : Form (n::g) :=
  .ar fun v => v .z = v (.s x) - 1

/-- The following upper calculus even allows all true universal numerical
    clauses. A finite, effective arithmetic fragment is specified separately. -/
inductive Close : {g : Ctx} → Hyps g → Prop where
  | clash {g : Ctx} {Γ : Hyps g} (a : Form g) : a ∈ Γ → a.neg ∈ Γ → Close Γ
  | cut {g : Ctx} {Γ : Hyps g} (a : Form g) : Close (a::Γ) → Close (a.neg::Γ) → Close Γ
  | thin {g : Ctx} {Γ Δ : Hyps g} : (∀ a, a ∈ Δ → a ∈ Γ) → Close Δ → Close Γ
  | dn {g : Ctx} {Γ : Hyps g} {a : Form g} : a.neg.neg ∈ Γ → Close (a::Γ) → Close Γ
  | pair {g : Ctx} {Γ : Hyps g} {a b : Form g} :
      a.conj b ∈ Γ → Close (a::b::Γ) → Close Γ
  | branch {g : Ctx} {Γ : Hyps g} {a b : Form g} :
      (a.conj b).neg ∈ Γ → Close (a.neg::Γ) → Close (b.neg::Γ) → Close Γ
  | fresh {g : Ctx} {k : Lev} {Γ : Hyps g} {a : Form (k::g)} :
      Form.ex k a ∈ Γ → Close (a::more k Γ) → Close Γ
  | useAt {g : Ctx} {k : Lev} {Γ : Hyps g} {a : Form (k::g)} (x : V g k) :
      (Form.ex k a).neg ∈ Γ → Close ((a.atV x).neg::Γ) → Close Γ
  | nonempty {g : Ctx} {Γ : Hyps g} (k : Lev) : Close (more k Γ) → Close Γ
  | arithmetic {g : Ctx} {Γ : Hyps g} :
      (∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) →
        (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v) → False) → Close Γ
  | number {g : Ctx} {Γ : Hyps g} (b : Cap g) (a : Numeric (n::g)) :
      Total b a → Close (Form.ar a::more n Γ) → Close Γ
  | replace {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x y : VN g) :
      eqF x y ∈ Γ → a.atV x ∈ Γ → Close (a.atV y::Γ) → Close Γ
  | zero {g : Ctx} {Γ : Hyps g} : Close (zeroF .z::more n Γ) → Close Γ
  | succ {g : Ctx} {Γ : Hyps g} (x : VN g) : Close (succF (.s x) .z::more n Γ) → Close Γ
  | pred {g : Ctx} {Γ : Hyps g} (x : VN g) : Close (predF x::more n Γ) → Close Γ
  | induction {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x : VN g) :
      (a.atV x).neg ∈ Γ → Close (zeroF .z::a.neg::more n Γ) →
      Close (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ)) →
      Close Γ
  | collect {g : Ctx} {k : Lev} {Γ : Hyps g} (a : Form (k::g)) :
      Close (setDef a::more (pwr k) Γ) → Close Γ

end FiniteTypes
