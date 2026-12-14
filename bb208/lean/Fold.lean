import Program

/-! Church tables. The type of the accumulator can change at every
    position. In particular no bound on the number of different types
    used in the course of a computation is required. -/
set_option autoImplicit false
namespace BBZ.Head
noncomputable section
abbrev Spec := (Nat → Nat) → Cl → Cand → Cand → Prop
def tests (spec : Spec) : Cand := fun s d =>
  ∃ y b c a f P Q, s = y::b::c::a ∧ Real y P ∧ Real b (Fn f) ∧ spec f c P Q ∧ Q a d

def spec : JT → Spec
  | [] => fun _ _ P Q => P = Q
  | .mk k m V _ g :: ts => fun f c P Q => ∃ A,
      Real c (tests (spec V) ⇾ Num m ⇾ Num k ⇾ Fn (f ∘ g) ⇾ P ⇾ A) ∧ spec ts f c A Q
termination_by W => sizeOf W

def Table (W : JT) := tests (spec W)
def rowC (r : J) (f : Nat → Nat) (P A : Cand) :=
   Table r.src ⇾ Num r.birth ⇾ Num r.k ⇾ Fn (f ∘ r.f) ⇾ P ⇾ A

variable {W V : JT} {r : J} {m : Nat} {f g p : Nat → Nat} {P Q : Cand}
  {c x : Cl} {e : Env} {t a b s : E}
@[simp] theorem spec_zero : spec [] f c P Q ↔ P = Q := by rw [spec]
theorem spec_cons : spec (r::W) f c P Q ↔
    ∃ A, Real c (rowC r f P A) ∧ spec W f c A Q := by cases r; rw [spec]; rfl

theorem spec_append : spec (V ++ W) f c P Q ↔ ∃ A, spec V f c P A ∧ spec W f c A Q := by
  induction V generalizing P with
  | nil => simp
  | cons r rs ih =>
    rw [List.cons_append,spec_cons]
    constructor
    · rintro ⟨A,h,i⟩
      obtain ⟨B,k,l⟩ := ih.mp i
      exact ⟨B,spec_cons.mpr ⟨A,h,k⟩,l⟩
    · rintro ⟨B,i,l⟩
      obtain ⟨A,h,k⟩ := spec_cons.mp i
      exact ⟨A,h,ih.mpr ⟨B,k,l⟩⟩

theorem spec_copy : spec (W.map (J.shift p g)) f c P Q ↔ spec W (f ∘ g) c P Q := by
  induction W generalizing P with
  | nil => simp
  | cons r rs ih =>
    simp only [List.map_cons,spec_cons,ih]
    rfl

theorem tableLam (h : ∀ y b c f P Q, Real y P → Real b (Fn f) → spec W f c P Q →
    Has (c::b::y::e) t Q) : Has e (three t) (Table W) := by
  rintro s d ⟨y,b,c,u,f,P,Q,rfl,hy,hb,l,k⟩
  exact .lam (.lam (.lam (h y b c f P Q hy hb l k)))

theorem tableApp (hw : Has e t (Table W)) (ha : Has e a P) (hb : Has e b (Fn f))
    (hc : spec W f (.close s e) P Q) : Has e (t ⬝ a ⬝ b ⬝ s) Q := by
  intro z d k
  exact .ap (.ap (.ap (hw ⟨_,_,_,_,_,_,_,rfl,ha,hb,hc,k⟩)))

theorem tableEmpty : Has e emptyTerm (Table []) := by
  apply tableLam; intro y b c f P Q hy _ h
  rw [←spec_zero.mp h]
  exact lookup (j:=2) rfl hy

/-- A table fold may pass its step function through a variable. -/
theorem spec_mono (hc : spec W f x P Q) (h : ∀ C, Real x C → Real c C) :
    spec W f c P Q := by
  induction W generalizing P with
  | nil => exact spec_zero.mpr (spec_zero.mp hc)
  | cons r rs ih =>
    obtain ⟨A,g,t⟩ := spec_cons.mp hc
    exact spec_cons.mpr ⟨A,h _ g,ih t⟩
theorem spec_var {j} (hc : spec W f x P Q) (l : e[j]? = some x) :
    spec W f (.close (.var j) e) P Q := spec_mono hc (fun _ a => lookup l a)

def Master (x : Cl) := ∀ C, (∀ e, Has e mainTerm C) → Real x C
def Call (W : JT) (m h y : Nat) := ∀ e, Has e mainTerm
  (bindC Master (Table W ⇾ Num m ⇾ Num h ⇾ Num y))

theorem masterVar {j} (hx : Master x) (h : e[j]? = some x) : Master (.close (.var j) e) :=
  fun C a => lookup h (hx C a)
theorem masterTerm : Master (.close mainTerm e) := fun _ a => a _

theorem selfApp {m h y} (hc : Call W m h y) (hx : Master (.close t e)) :
    Has e (t ⬝ t) (Table W ⇾ Num m ⇾ Num h ⇾ Num y) := apC (hx _ hc) hx

end
end BBZ.Head
