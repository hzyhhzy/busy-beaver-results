import ExtCollection
set_option autoImplicit false
namespace FiniteTypes
open Lev

/-! The extensional tableau. Higher equality is defined by pointwise
    equivalence. The last rule allows exchange of extensionally equal objects
    at every positive level. We give the numerical part every true universal clause. -/
inductive Refute : {g : Ctx} → Hyps g → Prop where
  | clash {g : Ctx} {Γ : Hyps g} (a : Form g) : a ∈ Γ → a.neg ∈ Γ → Refute Γ
  | cut {g : Ctx} {Γ : Hyps g} (a : Form g) : Refute (a::Γ) → Refute (a.neg::Γ) → Refute Γ
  | thin {g : Ctx} {Γ Δ : Hyps g} : (∀ a, a ∈ Δ → a ∈ Γ) → Refute Δ → Refute Γ
  | dn {g : Ctx} {Γ : Hyps g} {a : Form g} : a.neg.neg ∈ Γ → Refute (a::Γ) → Refute Γ
  | pair {g : Ctx} {Γ : Hyps g} {a b : Form g} :
      a.conj b ∈ Γ → Refute (a::b::Γ) → Refute Γ
  | branch {g : Ctx} {Γ : Hyps g} {a b : Form g} :
      (a.conj b).neg ∈ Γ → Refute (a.neg::Γ) → Refute (b.neg::Γ) → Refute Γ
  | fresh {g : Ctx} {k : Lev} {Γ : Hyps g} {a : Form (k::g)} :
      Form.ex k a ∈ Γ → Refute (a::more k Γ) → Refute Γ
  | useAt {g : Ctx} {k : Lev} {Γ : Hyps g} {a : Form (k::g)} (x : V g k) :
      (Form.ex k a).neg ∈ Γ → Refute ((a.atV x).neg::Γ) → Refute Γ
  | nonempty {g : Ctx} {Γ : Hyps g} (k : Lev) : Refute (more k Γ) → Refute Γ
  | arithmetic {g : Ctx} {Γ : Hyps g} :
      (∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) →
        (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v) → False) → Refute Γ
  | number {g : Ctx} {Γ : Hyps g} (b : Cap g) (a : Numeric (n::g)) :
      Total b a → Refute (Form.ar a::more n Γ) → Refute Γ
  | replace {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x y : VN g) :
      eqF x y ∈ Γ → a.atV x ∈ Γ → Refute (a.atV y::Γ) → Refute Γ
  | zero {g : Ctx} {Γ : Hyps g} : Refute (zeroF .z::more n Γ) → Refute Γ
  | succ {g : Ctx} {Γ : Hyps g} (x : VN g) : Refute (succF (.s x) .z::more n Γ) → Refute Γ
  | pred {g : Ctx} {Γ : Hyps g} (x : VN g) : Refute (predF x::more n Γ) → Refute Γ
  | induction {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x : VN g) :
      (a.atV x).neg ∈ Γ → Refute (zeroF .z::a.neg::more n Γ) →
      Refute (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ)) →
      Refute Γ
  | collect {g : Ctx} {k : Lev} {Γ : Hyps g} (a : Form (k::g)) :
      Refute (setDef a::more (pwr k) Γ) → Refute Γ
  | ext {g : Ctx} {k : Lev} {Γ : Hyps g} (x y : V g (pwr k)) (u : V g (pwr (pwr k))) :
      same x y ∈ Γ → Form.mem u x ∈ Γ → (Form.mem u y).neg ∈ Γ → Refute Γ

variable {g : Ctx} {Γ : Hyps g}
theorem inside {a : Form g} (i : a ∈ Γ) : tr a ∈ Γ.map tr :=
  List.mem_map.mpr ⟨_,i,rfl⟩

theorem erase (d : Refute Γ) : Close (Γ.map tr) := by
  induction d with
  | clash a i j => exact .clash (tr a) (inside i) (inside j)
  | cut a _ _ l h => exact .cut (tr a) l h
  | thin e _ u =>
    refine .thin ?_ u
    intro a i
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp i
    exact inside (e b h)
  | @dn _ _ a i _ u => exact .dn (a:=tr a) (inside i) u
  | @pair _ _ a b i _ u => exact .pair (a:=tr a) (b:=tr b) (inside i) u
  | @branch _ _ a b i _ _ u v => exact .branch (a:=tr a) (b:=tr b) (inside i) u v
  | @fresh _ _ _ a i _ u =>
    rw [List.map_cons,tr_more] at u
    exact .fresh (a:=tr a) (inside i) u
  | @useAt _ _ _ a x i _ u =>
    rw [List.map_cons,tr,Form.atV,tr_ren] at u
    exact .useAt (a:=tr a) x (inside i) u
  | nonempty k _ u => rw [tr_more] at u; exact .nonempty k u
  | arithmetic u =>
    exact .arithmetic (fun v h b => u v (fun a i => h a (inside i)) (fun a i => b a (inside i)))
  | number b a t _ d =>
    rw [List.map_cons,tr_more] at d
    exact .number b a t d
  | replace a x y i j _ u =>
    rw [List.map_cons,Form.atV,tr_ren] at u
    have hj := inside j
    rw [Form.atV,tr_ren] at hj
    exact .replace (tr a) x y (inside i) hj u
  | zero _ u => rw [List.map_cons,tr_more] at u;exact .zero u
  | succ x _ u => rw [List.map_cons,tr_more] at u;exact .succ x u
  | pred x _ u => rw [List.map_cons,tr_more] at u;exact .pred x u
  | induction a x i _ _ u v =>
    have hi := inside i
    rw [tr, Form.atV,tr_ren] at hi
    simp only [List.map_cons,tr_more,Form.up,tr,tr_ren] at u v
    exact .induction (tr a) x hi u v
  | @collect g k Γ a _ u =>
    rw [List.map_cons,tr_more] at u
    cases k with
    | n =>
      have e : tr (setDef a) = setDef (tr a) := by
        simp only [setDef,Form.all,Form.iffF,Form.imp,tr,tr_ren];rfl
      rw [e] at u
      exact .collect (tr a) u
    | pwr l => exact Classical.byContradiction fun s => liftCollection a s u
  | ext x y u h p q =>
    exact Classical.byContradiction fun s =>
      (Alias.atom (x:=x) (y:=y) (inside h)).family s (u:=u) (inside p) (inside q)

def Derivable (a : Form []) := Refute [a.neg]

theorem lower {R : Nat → Nat → Prop} (d : Derivable (bound R)) :
    Close [(bound R).neg] := erase d
#print axioms lower
end FiniteTypes
