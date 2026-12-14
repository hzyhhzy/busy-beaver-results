import Embedding

/-! The increasing union of the root orders. At height h+1 the first
    child is the previous root. Remove these leading zeroes to give
    every point in the direct limit a unique representative. -/
set_option autoImplicit false
namespace BBZ.Paths
noncomputable section
variable {h i j : Nat} {p q : List Nat}

def New (h : Nat) (p : List Nat) := h = 0 ∨ ∀ v, p ≠ 0 :: v

structure Place where
  height : Nat
  path : List Nat
  valid : ∃ y, Located (root height) path y
  first : New height path

def key (a : Place) := a.height :: a.path
def lt (a b : Place) := Before (key a) (key b)

theorem Place.eq {a b : Place} (h : a.height = b.height) (v : a.path = b.path) :
    a = b := by
  cases a; cases b; cases h; cases v; rfl

theorem total (a b : Place) : lt a b ∨ a = b ∨ lt b a := by
  rcases Before.cases (key a) (key b) with t|t|t
  · exact .inl t
  · obtain ⟨e,u⟩ := List.cons.inj t
    exact .inr (.inl (Place.eq e u))
  · exact .inr (.inr t)

theorem union_wf : WellFounded lt := by
  apply wf_of_least
  intro P w
  let hit := fun n => ∃ a, a.height = n ∧ P a
  obtain ⟨a,u⟩ := w
  obtain ⟨n,⟨b,rfl,e⟩,m⟩ := minNat hit ⟨a.height,a,rfl,u⟩
  let pick := fun p => ∃ t : Place, t.height = b.height ∧ t.path = p ∧ P t
  obtain ⟨y,d⟩ := b.valid
  obtain ⟨p,v,_,⟨z,hp,rfl,t⟩,k⟩ :=
    least (root_good b.height) pick ⟨b.path,y,d,b,rfl,rfl,e⟩
  refine ⟨z,t,?_⟩
  intro r g l
  rcases l with rlt|⟨eq,st⟩
  · rw [hp] at rlt
    exact m _ ⟨r,rfl,g⟩ rlt
  · have he := eq.trans hp
    have loc := r.valid
    rw [he] at loc
    obtain ⟨y,d⟩ := loc
    exact k r.path y d ⟨r,he,rfl,g⟩ st

def norm : Nat → List Nat → Nat × List Nat
  | k+1, 0::p => norm k p
  | h, p => (h,p)

theorem norm_height (h p) : (norm h p).1 ≤ h := by
  induction h generalizing p with
  | zero => exact Nat.le_refl _
  | succ h ih =>
    cases p with
    | nil => exact Nat.le_refl _
    | cons i p =>
      cases i with
      | zero => exact Nat.le_succ_of_le (ih _)
      | succ i => exact Nat.le_refl _

theorem norm_new (h p) : New (norm h p).1 (norm h p).2 := by
  induction h generalizing p with
  | zero => exact .inl rfl
  | succ h ih =>
    cases p with
    | nil => exact .inr fun _ e => by contradiction
    | cons i p =>
      cases i with
      | zero => exact ih _
      | succ i => exact .inr fun _ e => by simp [norm] at e

theorem norm_valid (v : ∃ y, Located (root h) p y) :
    ∃ y, Located (root (norm h p).1) (norm h p).2 y := by
  induction h generalizing p with
  | zero => exact v
  | succ h ih =>
    cases p with
    | nil => exact v
    | cons i p =>
      cases i with
      | succ _ => exact v
      | zero =>
        obtain ⟨y,d⟩ := v
        cases d with
        | down a b =>
          cases a.unique (zeroIndex h)
          exact ih ⟨_,b⟩

def includeAt (p : Point (root h)) : Place :=
  ⟨_,_,norm_valid p.property,norm_new _ _⟩

theorem include_raise (p : Point (root h)) :
    includeAt (raisePoint p) = includeAt p := rfl

def label (h : Nat) (p : List Nat) := (norm h p).1 :: (norm h p).2

theorem older (h p q) : Before (label h p) ((h+1)::q) := Or.inl
  (Nat.lt_succ_of_le (norm_height h p))

theorem newer (h p q) : ¬ Before ((h+1)::p) (label h q) :=
  fun l => Before.irrefl _ (Before.trans l (older h _ _))

theorem norm_pre (h p q) : Before (label h p) (label h q) ↔ Before p q := by
  induction h generalizing p q with
  | zero => simp [label,norm,Before]
  | succ h ih =>
    cases p with
    | nil =>
      cases q with
      | nil => simp [label,norm,Before]
      | cons j q =>
        cases j with
        | zero => exact iff_of_false (newer _ _ _) id
        | succ _ => simp [label,norm,Before]
    | cons i p =>
      cases q with
      | nil =>
        cases i with
        | zero => exact iff_of_true (older h p []) trivial
        | succ _ => simp [label,norm,Before]
      | cons j q =>
        cases i <;> cases j
        · change Before (label h p) (label h q) ↔ _
          simp [Before,ih]
        · rename_i j; exact iff_of_true (older h p ((j+1)::q)) (.inl (Nat.succ_pos _))
        · exact iff_of_false (newer _ _ _) (by simp [Before])
        · simp [label,norm,Before]

theorem include_pre (p q : Point (root h)) :
    lt (includeAt p) (includeAt q) ↔ pre p q := norm_pre _ _ _

theorem include_inj (p q : Point (root h)) (e : includeAt p = includeAt q) :
    p = q := by
  rcases pre_cases p q with t|t|t
  · have u := (include_pre _ _).mpr t
    rw [e] at u; exact False.elim (Before.irrefl _ u)
  · exact t
  · have u := (include_pre _ _).mpr t
    rw [e] at u; exact False.elim (Before.irrefl _ u)

theorem include_range (a : Place) (h : Nat) :
    (∃ p : Point (root h), includeAt p = a) ↔ a.height ≤ h := by
  constructor
  · rintro ⟨p,rfl⟩; exact norm_height _ _
  intro e
  induction e with
  | refl =>
    refine ⟨⟨a.path,a.valid⟩,?_⟩
    have he : norm a.height a.path = (a.height,a.path) := by
      obtain ⟨k,v,_,d⟩ := a
      change norm k v = (k,v)
      cases k with
      | zero => rfl
      | succ k =>
        cases v with
        | nil => rfl
        | cons i p =>
          cases i with
          | zero => exact False.elim ((d.resolve_left (Nat.succ_ne_zero k)) _ rfl)
          | succ _ => rfl
    exact Place.eq (congrArg Prod.fst he) (congrArg Prod.snd he)
  | step _ ih =>
    obtain ⟨p,l⟩ := ih
    exact ⟨raisePoint p,l⟩

def top (h : Nat) : Place := ⟨h,[],⟨_,.here⟩,.inr fun _ e => by contradiction⟩

theorem top_height (a : Place) (h : Nat) :
    (lt a (top h) ∨ a = top h) ↔ a.height ≤ h := by
  constructor
  · rintro (l|rfl)
    · rcases l with t|⟨t,_⟩
      · exact Nat.le_of_lt t
      · exact Nat.le_of_eq t
    · exact Nat.le_refl _
  intro e
  rcases Nat.eq_or_lt_of_le e with t|t
  · by_cases b : a.path = []
    · exact .inr (Place.eq t b)
    · refine .inl (.inr ⟨t,?_⟩)
      change Before a.path []
      cases r : a.path
      · contradiction
      · trivial
  · exact .inl (.inl t)

theorem proper (h) : lt (top h) (top (h+1)) := .inl (Nat.lt_succ_self h)
theorem unbounded (a : Place) : ∃ h, lt a (top h) :=
  ⟨a.height+1,.inl (Nat.lt_succ_self _)⟩

/-- The nth fundamental-sequence cut is precisely the initial segment
    up to and including the nth root. -/
theorem segment (a : Place) (h : Nat) :
    (∃ p : Point (root h), includeAt p = a) ↔ lt a (top h) ∨ a = top h :=
  (include_range _ _).trans (top_height _ _).symm

/-- Every presented provable linear order embeds into a bounded
    segment of this one well-order. -/
theorem bounded_embedding (a : OrderProof.Test) (proof : ZOmega.Proves (OrderProof.wo a))
    (line : ∀ i j, OrderProof.rel a i j ∨ i = j ∨ OrderProof.rel a j i) :
    ∃ h, ∃ f : Nat → Place, Embeds (OrderProof.rel a) lt f ∧ ∀ i, lt (f i) (top h) := by
  obtain ⟨h,_,f,e⟩ := provable_embedding a proof line
  refine ⟨h+1,fun i => includeAt (f i),⟨?_,?_⟩,?_⟩
  · intro i j he; exact e.inj (include_inj (f i) (f j) he)
  · intro i j; exact (e.strict i j).trans (include_pre _ _).symm
  · intro i; exact .inl (Nat.lt_succ_of_le (norm_height h (f i).val))

end
end BBZ.Paths
