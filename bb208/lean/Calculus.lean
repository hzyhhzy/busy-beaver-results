import Arithmetic

/-! A finite, classical tableau for Zω. All side conditions concern finite
    syntax. Fresh number terms, numbers, objects at all finite levels may be named.
    Equality at every positive level is extensional. -/
set_option autoImplicit false
namespace ZOmega
open FiniteTypes (Lev V VN Ctx keepArg)
open FiniteTypes.Lev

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
  | arithmetic {g : Ctx} {Γ : Hyps g} : Conflict Γ → Refute Γ
  | eval {g : Ctx} {Γ : Hyps g} (t : Tm g) :
      Refute (value t::more n Γ) → Refute Γ
  | replace {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x y : VN g) :
      eqF x y ∈ Γ → a.atV x ∈ Γ → Refute (a.atV y::Γ) → Refute Γ
  | zero {g : Ctx} {Γ : Hyps g} : Refute (zeroF .z::more n Γ) → Refute Γ
  | succ {g : Ctx} {Γ : Hyps g} (x : VN g) : Refute (succF (.s x) .z::more n Γ) → Refute Γ
  | induction {g : Ctx} {Γ : Hyps g} (a : Form (n::g)) (x : VN g) :
      (a.atV x).neg ∈ Γ → Refute (zeroF .z::a.neg::more n Γ) →
      Refute (succF (.s .z) .z::a.up n::(a.ren (keepArg n n)).neg::more n (more n Γ)) →
      Refute Γ
  | collect {g : Ctx} {k : Lev} {Γ : Hyps g} (a : Form (k::g)) :
      Refute (setDef a::more (pwr k) Γ) → Refute Γ
  | ext {g : Ctx} {k : Lev} {Γ : Hyps g} (x y : V g (pwr k)) (u : V g (pwr (pwr k))) :
      same x y ∈ Γ → Form.mem u x ∈ Γ → (Form.mem u y).neg ∈ Γ → Refute Γ

def Proves (a : Form []) := Refute [a.neg]

variable {g : Ctx} {Γ : Hyps g}
theorem inside {a : Form g} (i : a ∈ Γ) : compile a ∈ Γ.map compile :=
  List.mem_map.mpr ⟨_,i,rfl⟩

theorem includeProof (d : Refute Γ) : FiniteTypes.Refute (Γ.map compile) := by
  induction d with
  | clash a i j => exact .clash (compile a) (inside i) (inside j)
  | cut a _ _ l h => exact .cut (compile a) l h
  | thin e _ u =>
    refine .thin ?_ u
    intro a i
    obtain ⟨b,h,rfl⟩ := List.mem_map.mp i
    exact inside (e b h)
  | @dn _ _ a i _ u => exact .dn (a:=compile a) (inside i) u
  | @pair _ _ a b i _ u => exact .pair (a:=compile a) (b:=compile b) (inside i) u
  | @branch _ _ a b i _ _ u v => exact .branch (a:=compile a) (b:=compile b) (inside i) u v
  | @fresh _ _ _ a i _ u =>
    rw [List.map_cons,compile_more] at u
    exact .fresh (a:=compile a) (inside i) u
  | @useAt _ _ _ a x i _ u =>
    rw [List.map_cons,compile,Form.atV,rename] at u
    exact .useAt (a:=compile a) x (inside i) u
  | nonempty k _ u => rw [compile_more] at u; exact .nonempty k u
  | arithmetic u =>
    exact .arithmetic (fun v h b => conflict (e:=v) u
      ⟨fun a i => h a.val (inside i),fun a i => b a.val (inside i)⟩)
  | eval t _ d =>
    rw [List.map_cons,compile_more] at d
    exact .number _ _ (num_total t) d
  | replace a x y i j _ u =>
    rw [List.map_cons,Form.atV,rename] at u
    have hj := inside j
    rw [Form.atV,rename] at hj
    exact .replace (compile a) x y (inside i) hj u
  | zero _ u => rw [List.map_cons,compile_more] at u;exact .zero u
  | succ x _ u => rw [List.map_cons,compile_more] at u;exact .succ x u
  | induction a x i _ _ u v =>
    have hi := inside i
    rw [compile, Form.atV,rename] at hi
    simp only [List.map_cons,compile_more,Form.up,compile,rename] at u v
    exact .induction (compile a) x hi u v
  | collect a _ u =>
    simp only [List.map_cons,compile_more,setDef,Form.all,Form.iffF,Form.imp,compile,rename] at u
    exact .collect (compile a) u
  | ext x y u h p q => exact .ext x y u (inside h) (inside p) (inside q)

theorem extend {a : Form []} (d : Proves a) : FiniteTypes.Derivable (compile a) :=
  includeProof d
end ZOmega
