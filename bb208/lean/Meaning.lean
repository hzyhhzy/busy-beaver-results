import Names

/-! Interpretation of the finite-order calculus. The only modal connective
is negation. Its rank pays for restoration of an earlier table. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

def rank : {g : Ctx} → Form g → Nat
  | _, .ar _ => 0
  | _, .mem _ _ => 0
  | _, .neg A => rank A+1
  | _, .conj A B => max (rank A) (rank B)
  | _, .ex _ A => rank A

def Sat : {g : Ctx} → Form g → World q c → Env q c g → Prop
  | _, .ar a,_,e => a (nums e)
  | _, .mem (i:=k) X y,W,e => Bel W k (e X) (e y)
  | _, .neg A,W,e =>
    ∀ (Y : World q c) (f : Nat → Nat), Ext W Y (rank A+1) f → ¬ Sat A Y (act f e)
  | _, .conj A B,W,e => Sat A W e ∧ Sat B W e
  | _, .ex k A,W,e => ∃ v : Nm q c k, GoodName W k v ∧ Sat A W (push e v)

def TrueAll (Γ : Hyps g) (W : World q c) (e : Env q c g) :=
  ∀ a ∈ Γ, Sat a W e

variable {e : Env q c g} {A C : Form g} {Γ : Hyps g}

theorem Sat.sub (a : Sat A W e) (m : Ext W Y (rank A) f) :
    Sat A Y (act f e) := by
  induction A generalizing W Y with
  | ar _ => exact a
  | mem x y => exact Bel.sub a m
  | neg A ih =>
    intro Z g n s
    rw [act_comp] at s
    exact a Z (g ∘ f) (m.comp n) s
  | conj A C ia ic =>
    exact ⟨ia a.1 (m.weaken (Nat.le_max_left _ _)),
      ic a.2 (m.weaken (Nat.le_max_right _ _))⟩
  | ex k A ih =>
    obtain ⟨v,hv,t⟩ := a
    have r := ih t m
    rw [act_push] at r
    exact ⟨_,hv.move m,r⟩

theorem Sat.incl (a : Sat A W e) (m : Incl W Y) : Sat A Y e := by
  have t := a.sub (m _)
  rwa [act_id] at t
theorem Sat.conflict (a : Sat A.neg W e) (t : Sat A W e) : False := by
  apply a W id (Incl.refl W _)
  rwa [act_id]

def pull (r : Ren g b) (e : Env q c b) : Env q c g := fun _ v => e (r v)
@[simp] theorem pull_act (r : Ren g b) (e : Env q c b) :
    pull r (act f e) = act f (pull r e) := rfl
theorem pull_lift (r : Ren g b) (e : Env q c b) (a : Nm q c k) :
    pull (lift k r) (push e a) = push (pull r e) a := by
  funext _ x; cases x <;> rfl

@[simp] theorem rank_ren (r : Ren g b) (A : Form g) :
    rank (A.ren r) = rank A := by
  induction A generalizing b with
  | ar => rfl
  | mem => rfl
  | neg _ ih => simp [Form.ren,rank,ih]
  | conj _ _ ia ib => simp [Form.ren,rank,ia,ib]
  | ex _ _ ih => simp [Form.ren,rank,ih]

theorem sat_ren (r : Ren g b) (A : Form g) (W : World q c) (e : Env q c b) :
    Sat (A.ren r) W e ↔ Sat A W (pull r e) := by
  induction A generalizing b W with
  | ar => rfl
  | mem => rfl
  | neg _ ih => simp only [Form.ren,Sat,rank_ren,ih,pull_act]
  | conj _ _ ia ib => simp only [Form.ren,Sat,ia,ib]
  | ex _ _ ih => simp only [Form.ren,Sat,ih,pull_lift]

@[simp] theorem sat_up (A : Form g) (v : Nm q c k) :
    Sat (A.up k) W (push e v) ↔ Sat A W e := sat_ren (wk k) A _ _
@[simp] theorem sat_atV (A : Form (k::g)) (x : V g k) :
    Sat (A.atV x) W e ↔ Sat A W (push e (e x)) := by
  have eq : pull (plug x) e = push e (e x) := by
    funext _ v; cases v <;> rfl
  rw [Form.atV, sat_ren, eq]
@[simp] theorem sat_keep (A : Form (k::g)) (a : Nm q c k) (v : Nm q c t) :
    Sat (A.ren (keepArg k t)) W (push (push e v) a) ↔ Sat A W (push e a) := by
  unfold keepArg
  rw [sat_ren,pull_lift]
  rfl

theorem TrueAll.incl (a : TrueAll Γ W e) (m : Incl W Y) : TrueAll Γ Y e :=
  fun _ p => (a _ p).incl m
theorem TrueAll.add (t : TrueAll Γ W e) (a : Sat A W e) :
    TrueAll (A::Γ) W e := by
  intro C h
  rcases List.mem_cons.mp h with rfl|l
  · exact a
  · exact t _ l

theorem TrueAll.head (t : TrueAll (A::Γ) W e) : Sat A W e := t _ (.head _)
theorem TrueAll.tail (t : TrueAll (A::Γ) W e) : TrueAll Γ W e := fun _ p => t _ (.tail _ p)

theorem TrueAll.push (t : TrueAll Γ W e) (v : Nm q c k) :
    TrueAll (more k Γ) W (BBZ.push e v) := by
  intro a h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact (sat_up b v).mpr (t b hb)

end
end BBZ
