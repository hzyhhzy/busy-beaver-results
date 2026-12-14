import OrderProof
import Paths

/-! An ordinal lower comparison. For each input choose the least
    path whose final subtree fits it. This choice makes all the order
    comparisons compatible, even when child data coincide. -/
set_option autoImplicit false
namespace BBZ.Paths
open OrderProof
noncomputable section
variable {s : Node} {r : Nat → Nat → Prop} {i j : Nat}

def room (r : Nat → Nat → Prop) (i : Nat) (p : Point s) :=
  ∃ y, Located s p.val y ∧ FitsBelow r y i

theorem earlier_room (p : Point s) (a : room r i p) (e : r j i) :
    ∃ v : Point s, pre v p ∧ room r j v := by
  obtain ⟨y,d,f⟩ := a
  obtain ⟨t,c,x⟩ := f.previous e
  obtain ⟨m,l⟩ := Index.full c
  exact ⟨⟨_,t,d.add l⟩,earlier p.val m,t,d.add l,x⟩

theorem pre_cases (p q : Point s) : pre p q ∨ p = q ∨ pre q p := by
  rcases Before.cases p.val q.val with h|h|h
  · exact .inl h
  · exact .inr (.inl (Subtype.ext h))
  · exact .inr (.inr h)

/-- For this comparison, r need not be linear. -/
theorem ranking (good : Good s) (all : ∀ i, FitsBelow r s i) :
    ∃ f : Nat → Point s, ∀ i j, r i j → pre (f i) (f j) := by
  have L (i) := least_point good (room r i) ⟨⟨[],s,.here⟩,s,.here,all i⟩
  let f := fun i => (L i).choose
  refine ⟨f,?_⟩
  intro i j h
  obtain ⟨v,lt,m⟩ := earlier_room (f j) (L j).choose_spec.1 h
  rcases pre_cases (f i) v with e|rfl|e
  · exact Before.trans e lt
  · exact lt
  · exact False.elim ((L i).choose_spec.2 v m e)

structure Embeds {α β : Type} (r : α → α → Prop) (l : β → β → Prop)
    (f : α → β) : Prop where
  inj : ∀ {i j}, f i = f j → i = j
  strict : ∀ i j, r i j ↔ l (f i) (f j)

theorem reflects (line : ∀ i j, r i j ∨ i = j ∨ r j i)
    {f : Nat → Point s} (m : ∀ i j, r i j → pre (f i) (f j)) : Embeds r pre f := by
  constructor
  · intro i j e
    rcases line i j with t|t|t
    · have u := m i j t
      rw [e] at u
      exact False.elim (Before.irrefl _ u)
    · exact t
    · have u := m j i t
      rw [e] at u
      exact False.elim (Before.irrefl _ u)
  · intro i j
    refine ⟨m i j,?_⟩
    intro lt
    rcases line i j with t|rfl|t
    · exact t
    · exact False.elim (Before.irrefl _ lt)
    · exact False.elim (Before.irrefl _ (Before.trans lt (m _ _ t)))

theorem provable_ranking (a : Test) (d : ZOmega.Proves (wo a)) :
    ∃ h, ∃ f : Nat → Point (root h), ∀ i j, rel a i j → pre (f i) (f j) := by
  obtain ⟨h,e⟩ := OrderProof.bound d
  exact ⟨h,ranking (root_good h) e⟩

theorem provable_embedding (a : Test) (d : ZOmega.Proves (wo a))
    (line : ∀ i j, rel a i j ∨ i = j ∨ rel a j i) :
    ∃ h, WellFounded (@pre (root h)) ∧ ∃ f : Nat → Point (root h), Embeds (rel a) pre f := by
  obtain ⟨h,f,m⟩ := provable_ranking a d
  exact ⟨h,wellFounded _ (root_good h),f,reflects line m⟩

end
end BBZ.Paths
