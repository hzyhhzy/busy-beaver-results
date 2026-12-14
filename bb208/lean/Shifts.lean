import Trees

/-! Left shifts and removal of the temporary hashes. -/
set_option autoImplicit false
namespace BBZ.Binary
open Letter
variable {a b : Letter} {u v l r : Word}

def carry (a : Letter) := if a = z then SHL0 else SHL1
def send (a : Letter) := if a = z then CZ_C0 else CZ_C1

theorem liftStep (ha : Digit a) (hb : Digit b) (l r) :
    Via (atPort (carry a) (l++[b]) r) (atPort (carry b) l (a::r)) := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · window (Win.SHL0_z l r); arrive
  · window (Win.SHL0_o l r); arrive
  · window (Win.SHL1_z l r); arrive
  · window (Win.SHL1_o l r); arrive

theorem shiftWord (hu : Plain u) (ha : Digit a) (hb : Digit b) (l r) :
    Via (atPort (carry a) (l++[b]++u) r) (atPort (carry b) l (u++[a]++r)) := by
  induction u generalizing b l with
  | nil => walk (liftStep ha hb l r); arrive
  | cons c u ih =>
    walk (ih hu.tail hu.head (l++[b]))
    walk (liftStep hu.head hb l (u++[a]++r))
    arrive

theorem shiftGap (hu : Plain u) (ha : Digit a) (l r) :
    Via (atPort (carry a) (l++[h]++u) r) (atPort REW l (u++[a]++r)) := by
  cases u with
  | nil =>
    rcases ha with rfl|rfl
    · window (Win.SHL0_h l r); arrive
    · window (Win.SHL1_h l r); arrive
  | cons b u =>
    walk (shiftWord hu.tail ha hu.head (l++[h]) r)
    rcases hu.head with rfl|rfl
    · window (Win.SHL0_h l (u++[a]++r)); arrive
    · window (Win.SHL1_h l (u++[a]++r)); arrive

theorem gap (tr : Tail r) (l) :
    Via (atPort B (l++[h]) r) (atPort REW l r) := by
  rcases tr with rfl|⟨u,hu,rfl⟩
  · window (Win.B_hd l []); arrive
  · walk (scanB (hu.cat (by simp : Plain [z])) (l++[h]) [])
    window (Win.B_zd (l++[h]++u) [])
    walk (shiftGap hu digit_z l [])
    arrive

theorem wipe (hu : Plain u) (tr : Tail r) (l) :
    Via (atPort KZ_WIPE l (u++[h]++r)) (atPort REW l r) := by
  induction u generalizing l with
  | nil =>
    window (Win.KZ_WIPE_h l r)
    walk (gap tr l)
    arrive
  | cons a u ih =>
    have start : Via (atPort KZ_WIPE l ((a::u)++[h]++r))
        (atPort KZ_WIPE (l++[h]) (u++[h]++r)) := by
      rcases hu.head with rfl|rfl
      · window (Win.KZ_WIPE_z l (u++[h]++r)); arrive
      · window (Win.KZ_WIPE_o l (u++[h]++r)); arrive
    walk start
    walk (ih hu.tail (l++[h]))
    window (Win.REW_h l r)
    walk (gap tr l)
    arrive

theorem rewind (hl : Plain l) (r) :
    Via (atPort REW l r) (atPort D0 [] (l++r)) := by
  walk (scanREW hl [] r)
  window (Win.REW_d [] (l++r))
  arrive

theorem erase (hl : Plain l) (hu : Stem u) (tr : Tail r) :
    Via (atPort F (l++[h,d]) (u++[h]++r)) (atPort D0 [] (l++[z]++r)) := by
  window (Win.F_hd l (u++[h]++r))
  walk (wipe hu.plain tr (l++[z,h]))
  window (Win.REW_h (l++[z]) r)
  walk (gap tr (l++[z]))
  walk (rewind (hl.cat (by simp : Plain [z])) r)
  arrive

theorem doubleGap (hl : Plain l) (tv : Tail v) (tr : Tail r) :
    Via (atPort B (l++[h]++v++[h]) r) (atPort D0 [] (l++v++r)) := by
  walk (gap tr (l++[h]++v))
  walk (scanREW tv.plain (l++[h]) r)
  window (Win.REW_h l (v++r))
  walk (gap (tv.cat tr) l)
  walk (rewind hl (v++r))
  arrive

end BBZ.Binary
