import Routing

/-! Application. The copying loop duplicates a whole environment without
    knowing its length. The final marked letter is a zero. -/
set_option autoImplicit false
namespace BBZ.Binary
open Letter
variable {a : Letter} {l p q u v e s : Word}

theorem prepareLeft (hu : Stem (o::(u++[z]))) (r : Word) :
    Via (atPort D0 [] ([o,o,o,z,z,o]++u++[z,z]++r))
      (atPort E ([o]++u++[z,h,o,d]) r) := by
  have pl : Plain u := by simpa using hu.plain
  window (Win.D0_ooozz [] ([o]++u++[z,z]++r))
  walk (markTree hu [h,z,d] r)
  window (Win.F_hzd [] ([o]++u++[z,h]++r))
  walk (seekShift pl [z,d] r)
  window (Win.SHL1_zd [] (u++[z,h,d]++r))
  have mid : Plain (u++[z]) := by simp [pl]
  walk (scanKY_FIND mid [o] ([h,d]++r))
  window (Win.KY_FIND_zh ([o]++u) ([d]++r))
  walk (shiftWord pl digit_z digit_o [] ([h,d,d]++r))
  window (Win.SHL1_dd [] (u++[z,h,d,d]++r))
  walk (scanSHL_RET mid [o] ([h,d,d]++r))
  window (Win.SHL_RET_hd ([o]++u++[z]) ([d]++r))
  window (Win.E_dd ([o]++u++[z,h]) r)
  arrive

theorem prepareRight (hu : Stem (o::(u++[z]))) (l r : Word) :
    Via (atPort E (l++[o,d]) ([o]++u++[z,z]++r))
      (atPort E (l++[o,o]++u++[z,z,d]) r) := by
  have pl : Plain u := by simpa using hu.plain
  walk (markTree hu (l++[o,d]) r)
  window (Win.F_od l ([o]++u++[z,h]++r))
  walk (seekShift pl (l++[o,d]) r)
  window (Win.SHL1_od l (u++[z,h,d]++r))
  walk (scanB (show Plain (u++[z]) by simp [pl]) (l++[o,o]) ([h,d]++r))
  window (Win.B_h (l++[o,o]++u++[z]) ([d]++r))
  window (Win.E_zd (l++[o,o]++u++[z]) r)
  arrive

theorem sendBit (ha : Digit a) (hv : Plain v) (l r : Word) :
    Via (atPort (send a) (l++[h]++v) r) (atPort (carry a) l ([h]++v++r)) := by
  rcases ha with rfl|rfl
  · walk (scanCZ_C0 hv (l++[h]) r)
    window (Win.CZ_C0_h l (v++r))
    arrive
  · walk (scanCZ_C1 hv (l++[h]) r)
    window (Win.CZ_C1_h l (v++r))
    arrive

theorem insertBit (ha : Digit a) (hl : Plain l) (hv : Plain v) (r : Word) :
    Via (atPort (send a) ([o]++l++[h,o]++v) r)
      (atPort CZ_FIND ([o]++l++[a,h,o]) (v++r)) := by
  walk (sendBit ha (show Plain ([o]++v) by simp [hv]) ([o]++l) r)
  walk (shiftWord hl ha digit_o [] ([h,o]++v++r))
  window (Win.SHL1_dd [] (l++[a,h,o]++v++r))
  walk (scanSHL_RET (hl.cat (show Plain [a] by simp [ha])) [o] ([h,o]++v++r))
  window (Win.SHL_RET_ho ([o]++l++[a]) (v++r))
  arrive

theorem copyLetter (ha : Digit a) (l r : Word) :
    Via (atPort CZ_FIND l ([d,a]++r)) (atPort (send a) l ([a,d]++r)) := by
  rcases ha with rfl|rfl
  · window (Win.CZ_FIND_dz l r); arrive
  · window (Win.CZ_FIND_do l r); arrive

/-- l and v include the two copies of the already processed prefix. -/
theorem duplicate (hl : Plain l) (hv : Plain v) (hu : Plain u) (r : Word) :
    Via (atPort CZ_FIND ([o]++l++[h,o]) (v++[d]++u++[h]++r))
      (atPort B ([o]++l++u++[z,h,o]++v++u++[z,h]) r) := by
  induction u generalizing l v with
  | nil =>
    walk (scanCZ_FIND hv ([o]++l++[h,o]) ([d,h]++r))
    window (Win.CZ_FIND_dh ([o]++l++[h,o]++v) r)
    walk (insertBit digit_z hl hv ([z,h]++r))
    walk (scanCZ_FIND (show Plain (v++[z]) by simp [hv]) ([o]++l++[z,h,o]) ([h]++r))
    window (Win.CZ_FIND_h ([o]++l++[z,h,o]++v++[z]) r)
    arrive
  | cons a u ih =>
    have hx : Plain [a] := by simp [hu.head]
    walk (scanCZ_FIND hv ([o]++l++[h,o]) ([d,a]++u++[h]++r))
    walk (copyLetter hu.head ([o]++l++[h,o]++v) (u++[h]++r))
    walk (insertBit hu.head hl hv ([a,d]++u++[h]++r))
    walk (ih (hl.cat hx) (hv.cat hx) hu.tail)
    arrive

theorem application (tp : Branch p) (tq : Branch q) (te : Tree e) (ts : Tail s) :
    Via (atPort D0 [] ([o,o,o,z,z]++p++q++e++s))
      (atPort D0 [] (p++e++[o]++q++e++s)) := by
  obtain ⟨u,hu,rfl⟩ := tp
  obtain ⟨v,hv,rfl⟩ := tq
  obtain ⟨w,hw,rfl⟩ := te
  have pu : Plain u := by simpa using hu.plain
  have pv : Plain v := by simpa using hv.plain
  walk (prepareLeft hu ([o]++v++[z,z]++w++[z]++s))
  walk (prepareRight hv ([o]++u++[z,h]) (w++[z]++s))
  walk (markTree hw ([o]++u++[z,h,o,o]++v++[z,z,d]) s)
  window (Win.F_zzd ([o]++u++[z,h,o,o]++v) (w++[h]++s))
  have l : Plain (u++[z]) := by simp [pu]
  have m : Plain ([o]++v) := by simp [pv]
  walk (insertBit digit_z l m ([z,z,d]++w++[h]++s))
  have pl : Plain (u++[z,z]) := by simp [pu]
  have pr : Plain ([o]++v++[z,z]) := by simp [pv]
  walk (duplicate pl pr hw.plain s)
  have a : Plain ([o]++u++[z,z]++w++[z]) := by simp [pu,hw.plain]
  have b : Tail ([o,o]++v++[z,z]++w++[z]) :=
    .inr ⟨[o,o]++v++[z,z]++w,by simp [pv,hw.plain],rfl⟩
  walk (doubleGap a b ts)
  arrive

end BBZ.Binary
