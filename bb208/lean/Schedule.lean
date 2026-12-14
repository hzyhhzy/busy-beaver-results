import Loops

/-! Continuations in the second loop. A test at length i is an actual
    schedule of i calls, each equipped with its own realization proof. -/
set_option autoImplicit false
namespace BBZ.Head
noncomputable section

inductive Schedule (k : Nat) : JT → Nat → Nat → Nat → Prop where
  | zero {W m} : Schedule k W m 0 m
  | step {W m x i y} : Call W m k x → Schedule k (addJ W m k) x i y →
      Schedule k W m (i+1) y

variable {W : JT} {e : Env} {m h k i x y : Nat} {c : Cl}

def cont (k y i : Nat) : Cand := fun s d => ∃ W x,
  Schedule k W x i y ∧ (Table W ⇾ Num x ⇾ Num (y^y)) s d

theorem Real.ready (hq : Real c (cont k y i)) (a : Schedule k W m i y) :
    Real c (Table W ⇾ Num m ⇾ Num (y^y)) := fun ⦃_ _⦄ p => hq ⟨_,_,a,p⟩
theorem continuation (a : ∀ W m, Schedule k W m i y →
    Real c (Table W ⇾ Num m ⇾ Num (y^y))) : Real c (cont k y i) := by
  rintro s d ⟨W,m,b,p⟩
  exact a W m b p

theorem final_ok : Has e finalTerm (cont k y 0) := by
  apply continuation; intro W m l
  cases l
  apply lam; intro w _
  apply lam; intro x hx
  exact power (hx.here _) (hx.here _)

theorem pred_at {t} (hh : Has e t (Num h)) : Has e (pred ⬝ t) (Num (h-1)) :=
  ap (predecessor h) hh

theorem extend_ok (hw : Has e 1 (Table W)) (hm : Has e 0 (Num m)) (hh : Has e 4 (Num h)) :
    Has e extendTerm (Table (addJ W m (h-1))) := by
  apply tableLam; intro a b c f P Q ha hb s
  obtain ⟨X,r,z⟩ := spec_append.mp s
  obtain ⟨Y,j,l⟩ := spec_cons.mp z
  rw [spec_zero.mp l] at j
  let g := c::b::a::e
  have C : Has g 0 (Table W ⇾ Num m ⇾ Num (h-1) ⇾ Fn f ⇾ X ⇾ Q) := j.here _
  have B : Has g 1 (Fn f) := lookup (j:=1) rfl hb
  have A : Has g 2 P := lookup (j:=2) rfl ha
  have E' : Has g 4 (Table W) := hw.skip3 _ _ _
  have d := tableApp E' A B (spec_var (j:=0) r rfl)
  exact ap (ap (ap (ap (ap C E') (hm.skip3 _ _ _)) (pred_at (hh.skip3 _ _ _))) B) d

theorem next_ok (ht : Master (.close 4 e)) (hh : Has e 1 (Num h)) :
    Has e nextTerm (Step (cont (h-1) y)) := by
  apply universal; intro i
  apply lam; intro q hq
  apply continuation; intro W m a
  cases a with
  | step head rest =>
    apply lam; intro w hw
    apply lam; intro x hx
    let g := x::w::q::e
    have Q : Has g 2 (cont (h-1) y i) := lookup (j:=2) rfl hq
    have W' : Has g 1 (Table W) := lookup (j:=1) rfl hw
    have M : Has g 0 (Num m) := hx.here _
    have T : Master (.close 7 g) := masterBelow (masterBelow (masterBelow ht _) _) _
    have H : Has g 4 (Num h) := hh.skip3 _ _ _
    have k := ap (ap (ap (selfApp head T) W') M) (pred_at H)
    exact ap (ap (Q.ready rest) (extend_ok W' M H)) k

theorem grow_ok (a : Schedule (h-1) W m (m*h) y)
    (ht : Master (.close 4 e)) (hw : Has e 3 (Table W))
    (hh : Has e 1 (Num h)) (hr : Has e 0 (Num m)) :
    Has e growTerm (Num (y^y)) := by
  have l := times hr hh (cont (h-1) y) (next_ok ht hh)
  exact ap (ap ((ap l final_ok).ready a) hw) hr

theorem main_ok (loop : Outer W m W x) (a : Schedule (h-1) W x (x*h) y) :
    Call W m h (y^y) := by
  intro e
  apply lamC; intro t ht
  apply lam; intro w hw
  apply lam; intro n hn
  apply lam; intro l hl
  let g := l::n::w::t::e
  have T : Master (.close 3 g) := masterVar (j:=3) ht rfl
  have W' : Has g 2 (Table W) := lookup (j:=2) rfl hw
  have N : Has g 1 (Num m) := lookup (j:=1) rfl hn
  have R := loop_ok loop T W' N
  apply lets
  exact grow_ok a (masterBelow T _) (W'.there _) ((hl.here _).there _) (R.here _)

def Correct : Task → Nat → Prop
  | .main W m h,y => Call W m h y
  | .outer W m V,y => Outer W m V y
  | .inner W m r ts,y => Inner W m r ts y
  | .grow W m k i,y => Schedule k W m i y

theorem realizes {task : Task} (d : Done task y) : Correct task y := by
  induction d with
  | main _ _ loop a => exact main_ok loop a
  | outerNil => exact fun _ _ _ => spec_zero.mpr rfl
  | outerCons _ _ head rest => exact outer_cons head rest
  | innerNil => exact fun _ _ _ _ _ _ => spec_zero.mpr rfl
  | skip no _ rest => exact inner_cons (by rw [if_neg no]) rest
  | call yes _ _ head rest => exact inner_cons (by rw [if_pos yes]; exact head) rest
  | zero => exact Schedule.zero
  | step _ _ head rest => exact Schedule.step head rest

end
end BBZ.Head
