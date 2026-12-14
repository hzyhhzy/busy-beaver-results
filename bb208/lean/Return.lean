import Rows

/-! The alignment used for a return. Below the selected native position
    take the common prefix. Also identify every lower-level position with its
    image. The two prescriptions agree on their overlap. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open Classical
variable {A B : Tab} {f : Nat → Nat} {i j x : Nat}

def Low (B : Tab) (i j : Nat) := j < B.length ∧ level B j < level B i
def Hit (B : Tab) (f : Nat → Nat) (i x : Nat) :=
  ∃ j, Low B i j ∧ f j = x

def move (B : Tab) (f : Nat → Nat) (i x : Nat) :=
  if x < i then x else if h : Hit B f i x then h.choose else B.length+x

structure Gate (A B : Tab) (f : Nat → Nat) (i : Nat) : Prop where
  outer : Legal A
  inner : Legal B
  maps : Maps B A f
  lt : i < B.length
  native : Home B i
  fixed : f i = i

theorem Legal.gate (a : Legal A) {r : Row} (hr : r ∈ A)
    (hi : i < r.src.length) (h : Home r.src i) (e : r.f i = i) :
    Gate A r.src r.f i := by
  obtain ⟨j,hj,rfl⟩ := mem_cell hr
  exact ⟨a,a.sub hj,(a.fits hj).maps,hi,h,e⟩

namespace Gate
variable (g : Gate A B f i)
include g

theorem leftBound : i < A.length := g.fixed ▸ g.maps.into g.lt
theorem base : (cell A i).src = (cell B i).src := by
  simpa only [g.fixed] using g.maps.base g.lt
theorem nativeOut : Home A i := by
  unfold Home; rw [g.base]; exact g.native
theorem same : A.take i = B.take i := by
  rw [←(g.outer.fits g.leftBound).prior g.nativeOut,
      ←(g.inner.fits g.lt).prior g.native, g.base]
theorem before (h : x < i) : cell A x = cell B x := by
  rw [←cell_take h, g.same, cell_take h]
theorem fixLow (h : x < i) (l : level B x ≤ level B i) : f x = x := by
  have hx : x < (cell B i).src.length := by
    rw [show (cell B i).src.length = i from g.native]; exact h
  have hh := g.maps.hist g.lt hx (by
    rw [(g.inner.fits g.lt).prior g.native,level,cell_take h]; exact l)
  rw [g.fixed, (g.outer.fits g.leftBound).fixed g.nativeOut,
    (g.inner.fits g.lt).fixed g.native] at hh
  exact hh.symm

theorem reflect (h : Low B i j) (small : f j < i) : f j = j := by
  have e : level B (f j) = level B j := by
    rw [level,←g.before small]; exact g.maps.lvl h.1
  have t := g.fixLow small (Nat.le_of_lt (e.symm ▸ h.2))
  exact g.maps.inj (Nat.lt_trans small g.lt) h.1 t

theorem lowInv (h : Low B i j) : move B f i (f j) = j := by
  unfold move
  split
  · apply g.reflect h; assumption
  · have t : Hit B f i (f j) := ⟨j,h,rfl⟩
    rw [dif_pos t]
    exact g.maps.inj t.choose_spec.1.1 h.1 t.choose_spec.2

/-- A point is in the prefix, identified with a lower point, or fresh. -/
theorem casesOf (x : Nat) :
    (x < i ∧ move B f i x = x) ∨
    (∃ j, Low B i j ∧ f j = x ∧ move B f i x = j) ∨
    (i ≤ x ∧ ¬Hit B f i x ∧ move B f i x = B.length+x) := by
  by_cases p : x < i
  · exact .inl ⟨p,if_pos p⟩
  by_cases e : Hit B f i x
  · obtain ⟨j,h,rfl⟩ := e
    exact .inr (.inl ⟨j,h,rfl,g.lowInv h⟩)
  · exact .inr (.inr ⟨Nat.le_of_not_lt p,e,by simp [move,p,e]⟩)

theorem back (hx : x < A.length) :
    move B f i x < (glue B A (move B f i)).length ∧
    move B f i x ≤ B.length+x ∧
    (if move B f i x < B.length then
      if move B f i x < i then move B f i x else f (move B f i x)
    else move B f i x - B.length) = x := by
  rw [glue_length]
  have hi := g.lt
  rcases g.casesOf x with ⟨h,e⟩|⟨j,h,rfl,e⟩|⟨_,_,e⟩
  · rw [e,if_pos (Nat.lt_trans h hi),if_pos h]; omega
  · have he := h.1
    rw [e,if_pos he]
    refine ⟨by omega,by omega,?_⟩
    split
    · exact (g.fixLow (by assumption) (Nat.le_of_lt h.2)).symm
    · rfl
  · rw [e,if_neg (by omega)]; omega

theorem moveInj (hx : x < A.length) (hj : j < A.length)
    (eq : move B f i x = move B f i j) : x = j := by
  have a := (g.back hx).2.2
  rw [eq] at a
  exact a.symm.trans (g.back hj).2.2

theorem moved (hx : x < A.length) :
    level (glue B A (move B f i)) (move B f i x) = level A x ∧
    (cell (glue B A (move B f i)) (move B f i x)).src = (cell A x).src := by
  rcases g.casesOf x with ⟨lt,e⟩|⟨j,h,rfl,e⟩|⟨_,_,e⟩
  · simp only [level,e,cell_glue _ _ (Nat.lt_trans lt g.lt),g.before lt,and_self]
  · rw [e,level,cell_glue _ _ h.1]
    exact ⟨(g.maps.lvl h.1).symm,(g.maps.base h.1).symm⟩
  · simp only [level,e,cell_copy _ _ hx,shift_k,shift_src,and_self]

theorem history (hx : x < A.length) (hj : j < (cell A x).src.length)
    (l : level (cell A x).src j ≤ level A x) :
    (cell (glue B A (move B f i)) (move B f i x)).f j = move B f i ((cell A x).f j) := by
  rcases g.casesOf x with ⟨lt,e⟩|⟨y,h,rfl,e⟩|⟨_,_,e⟩
  · have he := Nat.lt_trans ((g.outer.fits hx).early hj) lt
    rw [e,cell_glue _ _ (Nat.lt_trans lt g.lt),←g.before lt, move, if_pos he]
  · rw [e,cell_glue _ _ h.1]
    rw [g.maps.base h.1] at hj
    rw [g.maps.base h.1,g.maps.lvl h.1] at l
    rw [g.maps.hist h.1 hj l]
    have m := (g.inner.fits h.1).maps
    exact (g.lowInv ⟨m.into hj, by rw [m.lvl hj]; exact Nat.lt_of_le_of_lt l h.2⟩).symm
  · rw [e,cell_copy _ _ hx]; rfl

theorem moves : Maps A (glue B A (move B f i)) (move B f i) :=
  ⟨fun h => (g.back h).1, g.moveInj, fun h => (g.moved h).1, fun h => (g.moved h).2,
   g.history⟩

theorem fresh (hx : x < A.length) :
    ¬ Home (glue B A (move B f i)) (B.length + x) := by
  rw [Home,cell_copy _ _ hx,shift_src]
  have := (g.outer.fits hx).shorter
  have := g.lt
  omega

theorem legal : Legal (glue B A (move B f i)) := by
  have cut (x) (h : x < (glue B A (move B f i)).length) :
      x < B.length ∨ ∃ j, j < A.length ∧ x = B.length+j := by
    rw [glue_length] at h
    by_cases e : x < B.length
    · exact .inl e
    · exact .inr ⟨x-B.length,by omega,by omega⟩
  constructor
  · intro x hx
    rcases cut x hx with lt|⟨j,hj,rfl⟩
    · exact (g.inner.fits lt).left lt _
    have old := g.outer.fits hj
    refine ⟨?_,?_,?_,fun z => False.elim (g.fresh hj z),fun z => False.elim (g.fresh hj z)⟩
    · rw [cell_copy _ _ hj,shift_src]
      exact Nat.le_trans old.shorter (Nat.le_add_left _ _)
    · rw [cell_copy _ _ hj,shift_src,shift_f]
      exact g.moves.comp old.maps
    · rw [cell_copy _ _ hj,shift_src,shift_f]
      intro l hl
      exact Nat.lt_of_le_of_lt (g.back (old.maps.into hl)).2.1 (Nat.add_lt_add_left (old.early hl) _)
  · intro x hx
    rcases cut x hx with lt|⟨j,hj,rfl⟩
    · rw [cell_glue _ _ lt]; exact g.inner.sub lt
    · rw [cell_copy _ _ hj,shift_src]; exact g.outer.sub hj

end Gate
end
end BBZ
