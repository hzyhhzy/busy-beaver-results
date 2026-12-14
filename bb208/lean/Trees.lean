import Scans

/-! A tree consists of a stem and its final zero. A fork has code
    1XY. The matching process on the stem restores every letter and
    the unmatched zero accounts for the single remaining hash. -/
set_option autoImplicit false
namespace BBZ.Binary
open Letter

inductive Stem : Word → Prop where
  | empty : Stem []
  | fork {u v} : Stem u → Stem v → Stem (o :: (u ++ [z] ++ v))

def Tree (w : Word) := ∃ u, Stem u ∧ w = u++[z]
def Branch (w : Word) := ∃ u, Stem (o::(u++[z])) ∧ w = o::(u++[z,z])
def Tail (w : Word) := w = [] ∨ ∃ u, Plain u ∧ w = u++[z]

variable {u v w : Word}

theorem Stem.plain (h : Stem u) : Plain u := by
  induction h with
  | empty => simp
  | fork _ _ left right => simp [left,right]

theorem Stem.shape (h : Stem u) : u = [] ∨ ∃ w, u = o::(w++[z]) := by
  induction h with
  | empty => exact .inl rfl
  | @fork u v a b _ ih =>
    apply Or.inr
    rcases ih with rfl|⟨w,rfl⟩
    · exact ⟨u,by simp⟩
    · exact ⟨u++[z,o]++w,by simp⟩

theorem Tree.leaf : Tree [z] := ⟨[],.empty,rfl⟩
theorem Tree.fork (a : Tree u) (b : Tree v) : Tree (o::(u++v)) := by
  obtain ⟨u,hu,rfl⟩ := a
  obtain ⟨v,hv,rfl⟩ := b
  exact ⟨_,.fork hu hv,by simp⟩
theorem Tree.plain (a : Tree u) : Plain u := by
  obtain ⟨u,hu,rfl⟩ := a
  simp [hu.plain]
theorem Tree.tail (a : Tree u) : Tail u := by
  obtain ⟨u,hu,rfl⟩ := a
  exact .inr ⟨_,hu.plain,rfl⟩
theorem Tree.branch (a : Tree u) (b : u ≠ [z]) : Branch u := by
  obtain ⟨u,hu,rfl⟩ := a
  rcases hu.shape with rfl|⟨p,rfl⟩
  · exact (b rfl).elim
  · exact ⟨p,hu,by simp⟩
theorem Branch.tree (a : Branch u) : Tree u := by
  obtain ⟨u,hu,rfl⟩ := a
  exact ⟨_,hu,by simp⟩
theorem Tail.plain (a : Tail u) : Plain u := by
  rcases a with rfl|⟨p,hp,rfl⟩
  · simp
  · simp [hp]
theorem Tail.cat (a : Tail u) (b : Tail v) : Tail (u++v) := by
  rcases b with rfl|⟨p,hp,rfl⟩
  · simpa using a
  · exact .inr ⟨_,a.plain.cat hp,by simp⟩
theorem Tail.cons {a} (b : Digit a) (h : Tail u) (ne : u ≠ []) : Tail (a::u) := by
  rcases h with rfl|⟨p,hp,rfl⟩
  · exact (ne rfl).elim
  · exact .inr ⟨a::p,plain_cons.mpr ⟨b,hp⟩,rfl⟩

theorem matchStem (hu : Stem u) (l r) :
    Via (atPort E l (u++r)) (atPort E (l++u) r) := by
  induction hu generalizing l r with
  | empty => arrive
  | @fork u v a _ left right =>
    window (Win.E_o l (u++[z]++v++r))
    walk (left (l++[h]) ([z]++v++r))
    window (Win.E_z (l++[h]++u) (v++r))
    walk (scanF a.plain (l++[h]) ([h]++v++r))
    window (Win.F_h l (u++[h]++v++r))
    walk (scanB a.plain (l++[o]) ([h]++v++r))
    window (Win.B_h (l++[o]++u) (v++r))
    walk (right (l++[o]++u++[z]) r)
    arrive

theorem markTree (hu : Stem u) (l r) :
    Via (atPort E l (u++[z]++r)) (atPort F l (u++[h]++r)) := by
  walk (matchStem hu l ([z]++r))
  window (Win.E_z (l++u) r)
  walk (scanF hu.plain l ([h]++r))
  arrive

end BBZ.Binary
