import Transfer

/-! The frozen counter controls all new labels, including those of copies
that cease to be representatives. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
variable {m n x y i j : Nat} {W : JT} {r t : J}

theorem self_gt (lo : 2 ≤ m) : m < m^m :=
  Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left lo m)

theorem self_mono (lo : 2 ≤ m) (le : m ≤ n) : m^m ≤ n^n :=
  Nat.le_trans (Nat.pow_le_pow_left le _) (Nat.pow_le_pow_right (by omega) le)

namespace Pairing
variable (a : Pairing m W r t)
include a

theorem moveBound (lo : 2 ≤ m) (hx : x < W.length) (lx : Live W x) :
    transport r t m (slot W x).tag < m^m := by
  rw [←a.moveTag hx lx]
  rcases a.positionCases x with ⟨lt,e⟩|⟨j,l,_,e⟩|⟨cut,no,e⟩
  · rw [copyJ,e,slot_join _ _ _ (Nat.lt_trans lt a.small)]
    exact Nat.lt_trans (a.source.mark (Nat.lt_trans lt a.small)).bound (self_gt lo)
  · rw [copyJ,e,slot_join _ _ _ (a.lower l).1]
    exact Nat.lt_trans (a.source.mark (a.lower l).1).bound (self_gt lo)
  · rw [a.moveTag hx lx,a.misses hx lx cut no]
    exact Nat.pow_lt_pow_left (a.aligned.mark hx).bound (by omega)

theorem large (hx : x < W.length) (l : Live (copyJ W r t m) (r.src.length+x)) :
    m < (slot (copyJ W r t m) (r.src.length+x)).tag := by
  obtain ⟨lx,e⟩ := a.newLive hx l
  have b := a.aligned.mark hx
  rw [e]
  exact Nat.lt_of_lt_of_le Nat.lt_two_pow_self
    (Nat.pow_le_pow_left (Nat.le_trans b.born (b.low lx)) m)

theorem advanced (hx : x < W.length) (l : Live (copyJ W r t m) (r.src.length+x)) :
    (slot (copyJ W r t m) (r.src.length+x)).birth <
    (slot (copyJ W r t m) (r.src.length+x)).tag := by
  have b := a.aligned.mark hx
  have h := Nat.lt_of_le_of_lt (b.low (a.newLive hx l).1) b.bound
  apply Nat.lt_trans _ (a.large hx l)
  rw [copyJ,slot_shift _ _ _ hx]; exact h

theorem markCopy (lo : 2 ≤ m) (hx : x < W.length) :
    Marked (copyJ W r t m) (r.src.length+x) (m^m) := by
  have b := a.aligned.mark hx
  have ah := Nat.lt_of_le_of_lt b.past hx
  have e : slot (copyJ W r t m) (r.src.length+x) =
      (slot W x).shift (pos r t) (transport r t m) := slot_shift _ _ _ hx
  constructor
  · rw [e]; exact b.born
  · rw [e,J.shift_tag,←b.echo]
    exact a.moveBound lo ah b.kept
  · rw [e]; exact a.moves.comp b.link
  · rw [e,J.shift_anchor]
    exact Nat.le_trans (a.past ah) (Nat.add_le_add_left b.past _)
  · rw [e,J.shift_anchor]; exact (a.moveLive ah).mpr b.kept
  · rw [e,J.shift_anchor,a.moveKey ah,J.shift_key,b.same]
  · rw [e,J.shift_anchor,a.moveTag ah b.kept,J.shift_tag,b.echo]
  · intro l; exact Nat.le_of_lt (a.advanced hx l)
  · intro l eq
    exact False.elim (Nat.ne_of_lt (a.advanced hx l) eq.symm)
  · intro he
    exfalso; apply a.gate.fresh (x:=x) (by rwa [flat_length])
    rw [flat_length]
    change Home (glue (flat r.src) (flat W) (pos r t)) _
    rw [←flat_joinJ _ _ _ (transport r t m)]
    exact (home_flat _ _).mpr he

omit a in
theorem cutPos {r t : J} {m : Nat} (h : x < (copyJ W r t m).length) :
    x < r.src.length ∨ ∃ j, j < W.length ∧ x = r.src.length + j := by
  rw [copyJ,joinJ_length] at h
  by_cases e : x < r.src.length
  · exact .inl e
  · exact .inr ⟨x-r.src.length,by omega,by omega⟩

theorem order (lo : 2 ≤ m) : SortedJ (copyJ W r t m) := by
  intro i j e h l rj
  rcases cutPos h with hj|⟨y,hy,rfl⟩
  · have hi := Nat.lt_trans e hj
    unfold copyJ at l rj ⊢
    rw [slot_join _ _ _ hi,slot_join _ _ _ hj]
    exact a.source.sorted e hj ((live_join _ _ _ hi).mp l) ((live_join _ _ _ hj).mp rj)
  rcases cutPos (Nat.lt_trans e h) with hi|⟨x,hx,rfl⟩
  · apply Nat.lt_trans _ (a.large hy rj)
    rw [copyJ,slot_join _ _ _ hi]
    exact (a.source.mark hi).bound
  obtain ⟨lx,ex⟩ := a.newLive hx l
  obtain ⟨ly,ey⟩ := a.newLive hy rj
  rw [ex,ey]
  exact Nat.pow_lt_pow_left (a.aligned.sorted (by omega) hy lx ly) (by omega)

theorem copy (lo : 2 ≤ m) : Aligned (m^m) (copyJ W r t m) := by
  have b := a.source.weaken (Nat.le_of_lt (self_gt lo))
  refine .intro ?_ (a.order lo) ?_ ?_
  · rw [copyJ,flat_joinJ]; exact a.gate.legal
  · intro x hx
    rcases cutPos hx with hi|⟨j,hj,rfl⟩
    · exact (b.mark hi).left hi _
    · exact a.markCopy lo hj
  · intro x hx
    rcases cutPos hx with hi|⟨j,hj,rfl⟩
    · rw [copyJ,slot_join _ _ _ hi]; exact b.sub hi
    · rw [copyJ,slot_shift _ _ _ hj,J.shift_src]
      exact (a.aligned.sub hj).weaken (Nat.le_of_lt (self_gt lo))

end Pairing
end
end BBZ
