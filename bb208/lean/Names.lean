import Worlds
import SyntaxO

/-! Names, their transport, and the persistent atomic membership relation.
An object has a moving coordinate, a fixed origin, and a predicate on worlds
and lower-type objects. World data contain no semantic objects. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

def typeSlot : Lev → Nat
  | n => 1
  | pwr k => typeSlot k + 1

theorem typeSlot_pos (k) : 1 ≤ typeSlot k := by cases k <;> simp [typeSlot]

def high : Ctx → Nat
  | [] => 0
  | k::g => max (typeSlot k) (high g)

theorem high_var (v : V g k) : typeSlot k ≤ high g := by
  induction v with
  | z => exact Nat.le_max_left _ _
  | s _ ih => exact Nat.le_trans ih (Nat.le_max_right _ _)

def Nm (q : Budget) (c : Nat) : Lev → Type
  | n => Nat
  | pwr k => Option (Nat × Nat × (World q c → Nm q c k → Prop))

def GoodName (W : World q c) : (k : Lev) → Nm q c k → Prop
  | n, v => Nat.le v W.x
  | pwr _, none => True
  | pwr k, some (j,_,_) => j < W.A.length ∧ level W.A j = typeSlot (pwr k)

def moveName (f : Nat → Nat) : (k : Lev) → Nm q c k → Nm q c k
  | n, a => a
  | pwr _, none => none
  | pwr _, some (j,p,P) => some (f j,p,P)

@[simp] theorem moveName_id (a : Nm q c k) : moveName id k a = a := by
  cases k with
  | n => rfl
  | pwr _ => cases a <;> rfl
theorem moveName_comp (a : Nm q c k) :
    moveName u k (moveName f k a) = moveName (u ∘ f) k a := by
  cases k with
  | n => rfl
  | pwr _ => cases a <;> rfl
theorem GoodName.move {a : Nm q c k} (ha : GoodName W k a) (e : Ext W Y d f) :
    GoodName Y k (moveName f k a) := by
  cases k with
  | n => exact Nat.le_trans ha e.le
  | pwr k =>
    rcases a with _|⟨j,p,P⟩
    · trivial
    · obtain ⟨b,l⟩ := ha
      exact ⟨e.map.into b,(e.map.lvl b).trans l⟩

def Undo (W : World q c) (h : Nat) (f u : Nat → Nat) : Prop :=
  ∀ ⦃j⦄, j < W.A.length → level W.A j < h → u (f j) = j

theorem Undo.name (a : Nm q c k) (ha : GoodName W k a) (l : typeSlot k < h)
    (b : Undo W h f u) : moveName u k (moveName f k a) = a := by
  cases k with
  | n => rfl
  | pwr k =>
    rcases a with _|⟨j,p,P⟩
    · rfl
    · obtain ⟨e,m⟩ := ha
      change some (u (f j), p, P) = some (j,p,P)
      rw [b e (m.symm ▸ l)]

abbrev Env (q : Budget) (c : Nat) (g : Ctx) := ∀ ⦃k⦄, V g k → Nm q c k

def push (e : Env q c g) (v : Nm q c k) : Env q c (k::g)
  | _, .z => v
  | _, .s i => e i

def Wf (W : World q c) (e : Env q c g) : Prop :=
  ∀ ⦃k⦄ (v : V g k), GoodName W k (e v)
def act (f : Nat → Nat) (e : Env q c g) : Env q c g :=
  fun ⦃k⦄ v => moveName f k (e v)
def nums (e : Env q c g) : VN g → Nat := fun v => e v

variable {e : Env q c g}

theorem Wf.push {v : Nm q c k} (he : Wf W e) (hv : GoodName W k v) :
    Wf W (BBZ.push e v) := by
  intro _ w
  cases w with
  | z => exact hv
  | s i => exact he i

theorem Wf.carry (he : Wf W e) (x : Ext W Y d f) : Wf Y (BBZ.act f e) :=
  fun _ v => (he v).move x

@[simp] theorem act_id (e : Env q c g) : act id e = e := by
  funext k v
  exact moveName_id _
theorem act_comp (e : Env q c g) : act u (act f e) = act (u ∘ f) e := by
  funext k v
  exact moveName_comp _
theorem act_push (e : Env q c g) (a : Nm q c k) :
    act f (push e a) = push (act f e) (moveName f k a) := by
  funext _ v
  cases v <;> rfl
theorem Wf.incl (he : Wf W e) (i : Incl W Y) : Wf Y e := by
  have t := he.carry (i 0)
  rwa [act_id] at t

theorem Wf.undo (he : Wf W e) (l : high g < h) (b : Undo W h f u) :
    act u (act f e) = e := by
  funext k v
  exact b.name _ (he v) (Nat.lt_of_le_of_lt (high_var v) l)
theorem Wf.fixed (he : Wf W e) (h : ∀ ⦃j⦄, j < W.A.length → u j = j) :
    act u e = e := by
  funext k v
  cases k with
  | n => rfl
  | pwr k =>
    change moveName u _ (e v) = e v
    have va := he v
    generalize e v = a at va ⊢
    rcases a with _|⟨j,p,P⟩
    · rfl
    · obtain ⟨b,_⟩ := va
      change some (u j,p,P) = some (j,p,P)
      rw [h b]

/-- The fixed object at type 1 is the cut carried by the world.
    The other fixed objects are empty. -/
def fixedSet (W : World q c) : (k : Lev) → Nm q c k → Prop
  | n, a => W.cut a
  | pwr _, _ => False

/-- Every ordinary membership comes with an admissible witness from a
    world whose table is the source of a row still present here. -/
def Bel (W : World q c) (k : Lev) (X : Nm q c (pwr k)) (a : Nm q c k) : Prop :=
  match X with
  | none => fixedSet W k a
  | some (j,p,V) => ∃ (P : World q c) (s : Nat) (f : Nat → Nat) (z : Nm q c k),
    P.x ≤ W.x ∧ Keeps P W ∧ p < P.A.length ∧ Home P.A p ∧ level P.A p = typeSlot (pwr k) ∧
    Row.mk s P.A f ∈ W.A ∧ f p = j ∧ GoodName P k z ∧ moveName f k z = a ∧ V P z

theorem Bel.sub {X : Nm q c (pwr k)} {a : Nm q c k} (m : Bel W k X a)
    (e : Ext W Y d u) : Bel Y k (moveName u (pwr k) X) (moveName u k a) := by
  rcases X with _|⟨j,p,V⟩
  · cases k with
    | n => exact e.keeps _ m
    | pwr _ => exact m
  · obtain ⟨P,s,f,z,le,keep,hp,hn,sh,row,fj,good,mz,b⟩ := m
    exact ⟨P,s,u ∘ f,z,Nat.le_trans le e.le,keep.trans e.keeps,hp,hn,sh,e.copies _ row,
      congrArg u fj,good,(moveName_comp _).symm.trans (congrArg (moveName u k) mz),b⟩

end
end BBZ
