import Shifts

/-! Abstraction and environment lookup. -/
set_option autoImplicit false
namespace BBZ.Binary
open Letter
variable {p u v e x s : Word} {n : Nat}

def pairs : Nat → Word
  | 0 => []
  | j+1 => [o,z] ++ pairs j
def index (j : Nat) := pairs (j+1) ++ [z]
theorem pairs_plain (n) : Plain (pairs n) := by
  induction n <;> simp_all [pairs]
theorem index_plain (n) : Plain (index n) := by simp [index,pairs_plain]

theorem bindClosure (tp : Tree p) (rest) :
    Via (atPort D0 [] ([o,o,z,z]++p++rest)) (atPort D0 [] (p++[o]++rest)) := by
  obtain ⟨u,hu,rfl⟩ := tp
  window (Win.D0_oozz [] (u++[z]++rest))
  walk (markTree hu [z,d] rest)
  window (Win.F_dzd [] (u++[h]++rest))
  walk (scanES hu.plain [h] ([h]++rest))
  window (Win.ES_h ([h]++u) rest)
  walk (shiftGap hu.plain digit_z [] ([o]++rest))
  walk (rewind empty_plain (u++[z,o]++rest))
  arrive

theorem dispatch (te : Tree e) (tr : Tail s) :
    Via (atPort D0 [] ([o,z,z,o]++e++s)) (atPort D0 [] ([z]++s)) := by
  obtain ⟨u,hu,rfl⟩ := te
  window (Win.D0_ozzo [] (u++[z]++s))
  walk (markTree hu [h,d] s)
  walk (erase empty_plain hu tr)
  arrive

theorem nextIndex (n) (l r : Word) :
    Via (atPort VAR l (pairs n++r)) (atPort VAR (l++pairs n) r) := by
  induction n generalizing l with
  | zero => rw [pairs]; arrive
  | succ n ih =>
    rw [pairs]
    window (Win.VAR_oz l (pairs n++r))
    walk (ih (l++[o,z]))
    arrive

theorem seekShift (hu : Plain u) (l r : Word) :
    Via (atPort KY_FIND l ([o]++u++[z,h]++r))
      (atPort SHL1 l (u++[z,h,d]++r)) := by
  walk (scanKY_FIND (show Plain ([o]++u++[z]) by simp [hu]) l ([h]++r))
  window (Win.KY_FIND_zh (l++[o]++u) r)
  walk (shiftWord hu digit_z digit_o l ([h,d]++r))
  arrive

theorem seekEnv (hu : Stem u) (l r : Word) :
    Via (atPort KY_FIND (l++[h,d]) (u++[h]++r))
      (atPort E (l++[z]++u++[h,d]) r) := by
  rcases hu.shape with rfl|⟨p,rfl⟩
  · window (Win.KY_FIND_hdh l r); arrive
  have plain : Plain p := by simpa using hu.plain
  walk (seekShift plain (l++[h,d]) r)
  window (Win.SHL1_hd l (p++[z,h,d]++r))
  walk (scanSHL_RET (show Plain (p++[z]) by simp [plain]) (l++[z,o]) ([h,d]++r))
  window (Win.SHL_RET_hd (l++[z,o]++p++[z]) r)
  arrive

theorem skipClosure (te : Tree e) (tx : Tree x) (ts : Tail s) (j) :
    Via (atPort D0 [] (index (j+1)++[o]++e++x++s))
        (atPort D0 [] (index j++e++s)) := by
  obtain ⟨u,hu,rfl⟩ := te
  obtain ⟨v,hv,rfl⟩ := tx
  simp only [index,pairs]
  window (Win.D0_ozoz [] (pairs j++[z,o]++u++[z]++(v++[z]++s)))
  walk (nextIndex j [o,z] ([z,o]++u++[z]++(v++[z]++s)))
  window (Win.VAR_zo ([o,z]++pairs j) (u++[z]++(v++[z]++s)))
  walk (markTree hu ([o,z]++pairs j++[d,d]) (v++[z]++s))
  window (Win.F_dd ([o,z]++pairs j) (u++[h]++(v++[z]++s)))
  walk (seekEnv hu ([o,z]++pairs j) (v++[z]++s))
  walk (markTree hv ([o,z]++pairs j++[z]++u++[h,d]) s)
  have p : Plain ([o,z]++pairs j++[z]++u) := by simp [pairs_plain,hu.plain]
  walk (erase p hv ts)
  arrive

end BBZ.Binary
