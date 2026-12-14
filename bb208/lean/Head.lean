import Std

/-! The head evaluator. Its observable is the number of successor markers,
    not the length of a beta reduction. The same marker serves as zero
    when it has no argument. No normalization theorem is assumed. -/
set_option autoImplicit false
namespace BBZ.Head

inductive E where
  | var (j : Nat)
  | ap (p q : E)
  | lam (p : E)
instance (n : Nat) : OfNat E n := ⟨.var n⟩
infixl:72 " ⬝ " => E.ap

inductive Cl where
  | mark
  | close (t : E) (e : List Cl)
abbrev Env := List Cl
abbrev Stack := List Cl

inductive Runs : Cl → Stack → Nat → Prop where
  | zero : Runs .mark [] 0
  | next {x d} : Runs x [] d → Runs .mark [x] (d+1)
  | hit {e x s d} : Runs x s d → Runs (.close (.var 0) (x::e)) s d
  | miss {e x s d j} : Runs (.close (.var j) e) s d →
      Runs (.close (.var (j+1)) (x::e)) s d
  | lam {e x s d t} : Runs (.close t (x::e)) s d →
      Runs (.close (.lam t) e) (x::s) d
  | ap {e s d p q} : Runs (.close p e) (.close q e :: s) d →
      Runs (.close (.ap p q) e) s d

/-- A candidate specifies stack tests and their desired observations.
    A closure passes the candidate if all those tests terminate correctly. -/
abbrev Cand := Stack → Nat → Prop
def Real (c : Cl) (P : Cand) := ∀ ⦃s d⦄, P s d → Runs c s d
abbrev Has (e : Env) (t : E) := Real (.close t e)
def anyC : Cand := fun _ _ => False
def arrow (A B : Cand) : Cand := fun s d =>
  ∃ x a, s = x::a ∧ Real x A ∧ B a d
infixr:60 " ⇾ " => arrow

def each {ι : Type} (P : ι → Cand) : Cand := fun s d => ∃ i, P i s d
def bindC (U : Cl → Prop) (B : Cand) : Cand := fun s d =>
  ∃ x a, s = x::a ∧ U x ∧ B a d

variable {A B C : Cand} {e : Env} {t p q : E} {j i d : Nat} {x y : Cl}
    {ι : Type} {P : ι → Cand}

theorem trivialC (x) : Real x anyC := fun ⦃_ _⦄ h => False.elim h
theorem Real.special (a : Real x (each P)) (i : ι) : Real x (P i) :=
  fun ⦃_ _⦄ h => a ⟨i,h⟩
theorem universal (h : ∀ i, Real x (P i)) : Real x (each P) := by
  rintro s d ⟨i,b⟩; exact h i b

theorem Real.here (a : Real x A) (e : Env) : Has (x::e) 0 A :=
  fun ⦃_ _⦄ h => .hit (a h)
theorem Real.there (a : Has e (.var j) A) (x : Cl) :
    Has (x::e) (.var (j+1)) A := fun ⦃_ _⦄ h => .miss (a h)

theorem lookup (h : e[j]? = some x) (a : Real x A) : Has e (.var j) A := by
  induction e generalizing j with
  | nil => simp at h
  | cons y e ih =>
    cases j with
    | zero =>
      have eq : y = x := by simpa using h
      subst y; exact a.here _
    | succ j => exact (ih (by simpa using h)).there _

theorem lam (h : ∀ z, Real z A → Has (z::e) t B) : Has e (.lam t) (A ⇾ B) := by
  rintro s d ⟨x,u,rfl,hx,b⟩
  exact .lam (h x hx b)

theorem ap (hf : Has e p (A ⇾ B)) (hx : Has e q A) :
    Has e (p ⬝ q) B := fun ⦃_ _⦄ h => .ap (hf ⟨_,_,rfl,hx,h⟩)

theorem lamC {U : Cl → Prop} (h : ∀ z, U z → Has (z::e) t B) :
    Has e (.lam t) (bindC U B) := by
  rintro s d ⟨x,u,rfl,hx,b⟩
  exact .lam (h x hx b)

theorem apC {U : Cl → Prop} (hf : Has e p (bindC U B)) (hx : U (.close q e)) :
    Has e (p ⬝ q) B := fun ⦃_ _⦄ h => .ap (hf ⟨_,_,rfl,hx,h⟩)

theorem lets (h : Has (.close q e::e) p C) : Has e (.lam p ⬝ q) C :=
  fun ⦃_ _⦄ b => .ap (.lam (h b))

abbrev Step (P : Nat → Cand) := each fun j => P j ⇾ P (j+1)
def Num (n : Nat) : Cand := each fun P : Nat → Cand => Step P ⇾ P 0 ⇾ P n
def Fn (f : Nat → Nat) : Cand := each fun n => Num n ⇾ Num (f n)
abbrev View (i : Nat) : Cand := fun s d => s = [] ∧ d = i

theorem numeral {n} (a : Real x (Num n)) (P : Nat → Cand) :
    Real x (Step P ⇾ P 0 ⇾ P n) := a.special P

theorem observe {n} (a : Real x (Num n)) : Runs x [.mark,.mark] n := by
  have inc : Real .mark (Step View) := by
    apply universal
    rintro i s d ⟨z,u,rfl,hz,rfl,rfl⟩
    exact .next (hz (show View i [] i from ⟨rfl,rfl⟩))
  have nil : Real .mark (View 0) := by rintro s d ⟨rfl,rfl⟩; exact .zero
  exact numeral a View ⟨_,_,rfl,inc,_,_,rfl,nil,rfl,rfl⟩

end BBZ.Head
