import Head

/-! Arithmetic of the four small closed macros. The use of all stack
    candidates in Num permits iteration at different types, including
    iterations of function and continuation transformers. -/
set_option autoImplicit false
namespace BBZ.Head

def ident : E := .lam 0
def pred : E := .lam (.lam (.lam
  (2 ⬝ (.lam (.lam (0 ⬝ (1 ⬝ 3)))) ⬝ (.lam 1) ⬝ ident)))
def less : E := .lam (.lam (.lam (1 ⬝ pred ⬝ 2 ⬝ (.lam 1))))
def four : E := .lam (.lam (1 ⬝ (1 ⬝ (1 ⬝ (1 ⬝ 0)))))

variable {A B : Cand} {P : Nat → Cand} {e : Env} {p q a b : E} {m n x y i j : Nat}

theorem identity (A : Cand) : Has e ident (A ⇾ A) :=
  lam fun _ h => h.here _
theorem identity_fn : Has e ident (Fn id) := universal fun _ => identity _

theorem four_num : Has e four (Num 4) := by
  apply universal; intro P
  apply lam; intro f hf
  apply lam; intro x hx
  have h : Has (x::f::e) 1 (Step P) := lookup (j:=1) rfl hf
  exact ap (h.special 3) (ap (h.special 2) (ap (h.special 1) (ap (h.special 0) (hx.here _))))

def advance (P : Nat → Cand) (k : Nat) := each fun i => P i ⇾ P (i+k)
theorem stride (c : Cl) (h : Real c (Num m)) (P : Nat → Cand) (k : Nat) :
    Real c (advance P k ⇾ advance P (k*m)) := by
  rintro s d ⟨g,u,rfl,hg,i,b⟩
  let Q := fun j => P (i+k*j)
  have hstep : Real g (Step Q) := by
    apply universal; intro j
    simp only [Q,Nat.mul_succ,←Nat.add_assoc]
    exact hg.special (i+k*j)
  exact numeral h Q ⟨_,_,rfl,hstep,b⟩

theorem power (a : Has e p (Num m)) (b : Has e q (Num n)) :
    Has e (p ⬝ q) (Num (n^m)) := by
  apply universal; intro P
  let Q := fun i => advance P (n^i)
  have z : Real (.close q e) (Step Q) := by
    apply universal; intro i
    simp only [Q,Nat.pow_succ]; exact stride _ b _ _
  have eq : Q 0 = Step P := by simp [Q,advance,Step]
  have h := ap (numeral a Q) z
  rw [eq] at h
  rintro s d ⟨f,t,rfl,hf,j⟩
  exact h ⟨_,_,rfl,hf,0,by simpa using j⟩

theorem times (a : Has e p (Num m)) (b : Has e q (Num n)) (P : Nat → Cand)
    {g : E} (f : Has e g (Step P)) : Has e (p ⬝ (q ⬝ g)) (P 0 ⇾ P (m*n)) := by
  let Q := fun j => P (j*n)
  have s : Has e (q ⬝ g) (Step Q) := by
    apply universal; intro i
    simp only [Q,Nat.succ_mul]
    exact ap (numeral b (fun j => P (i*n+j))) (universal (fun j => f.special (i*n+j)))
  have h := ap (numeral a Q) s
  simp only [Q,Nat.zero_mul] at h
  exact h

def both (A B : Cand) : Cand := fun s d => A s d ∨ B s d
theorem both_real {c : Cl} (h : Real c A) (k : Real c B) : Real c (both A B) := by
  intro s d l; exact Or.elim l (fun x => h x) (fun x => k x)
theorem Real.first {c : Cl} (h : Real c (both A B)) : Real c A :=
  fun ⦃_ _⦄ i => h (.inl i)
theorem Real.second {c : Cl} (h : Real c (both A B)) : Real c B :=
  fun ⦃_ _⦄ i => h (.inr i)

def prev (P : Nat → Cand) (n : Nat) :=
  both (Step P ⇾ P n) ((P (n-1) ⇾ P (n-1)) ⇾ P (n-1))

theorem predecessor (n) : Has e pred (Num n ⇾ Num (n-1)) := by
  apply lam; intro u hu
  apply universal; intro P
  apply lam; intro f hf
  apply lam; intro x hx
  have ini : Has (x::f::u::e) (.lam 1) (prev P 0) := by
    apply both_real <;> apply lam <;> intro v hv <;> exact lookup (j:=1) rfl hx
  have step : Has (x::f::u::e) (.lam (.lam (0 ⬝ (1 ⬝ 3)))) (Step (prev P)) := by
    apply universal; intro i
    apply lam; intro g hg
    have val (h : Cl) : Has (h::g::x::f::u::e) (1 ⬝ 3) (P i) :=
      ap (lookup (j:=1) rfl hg.first) (lookup (j:=3) rfl hf)
    apply both_real
    · apply lam; intro h hh
      exact ap ((hh.here _).special i) (val h)
    · apply lam; intro h hh
      exact ap (hh.here _) (val h)
  have un : Has (x::f::u::e) 2 (Num n) := lookup (j:=2) rfl hu
  exact ap (ap (ap (numeral un (prev P)) step) ini).second (identity _)

theorem subtract (h : Has e p (Num x)) (k : Has e q (Num y)) :
    Has e (p ⬝ pred ⬝ q) (Num (y-x)) := by
  let Q := fun i => Num (y-i)
  have z : Has e pred (Step Q) := by
    apply universal; intro i
    simp only [Q,←Nat.sub_sub]
    exact predecessor _
  exact ap (ap (numeral h Q) z) k

theorem less_type (x y : Nat) (A B) :
    Has e less (Num y ⇾ Num x ⇾ A ⇾ B ⇾ if x < y then A else B) := by
  apply lam; intro z hz
  apply lam; intro w hw
  apply lam; intro c hc
  let Q := fun i : Nat => if 0 < i then A else B
  have z' : Has (c::w::z::e) 2 (Num y) := lookup (j:=2) rfl hz
  have w' : Has (c::w::z::e) 1 (Num x) := lookup (j:=1) rfl hw
  have step : Has (c::w::z::e) (.lam 1) (Step Q) := by
    apply universal; intro i
    apply lam; intro t _
    exact lookup (j:=1) rfl hc
  have h := ap (numeral (subtract w' z') Q) step
  simpa only [Q,show 0 < y-x ↔ x < y by omega, Nat.lt_irrefl,if_false] using h

theorem yes (hy : Has e p (Num y)) (hx : Has e q (Num x)) (lt : x < y)
    (h : Has e a A) : Has e (less ⬝ p ⬝ q ⬝ a ⬝ b) A := by
  have t := less_type (e:=e) x y A anyC
  rw [if_pos lt] at t
  exact ap (ap (ap (ap t hy) hx) h) (trivialC _)

theorem no (hy : Has e p (Num y)) (hx : Has e q (Num x)) (le : y ≤ x)
    (h : Has e b B) : Has e (less ⬝ p ⬝ q ⬝ a ⬝ b) B := by
  have t := less_type (e:=e) x y anyC B
  rw [if_neg (Nat.not_lt_of_le le)] at t
  exact ap (ap (ap (ap t hy) hx) (trivialC _)) h

end BBZ.Head
