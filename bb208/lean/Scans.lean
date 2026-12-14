import Windows

/-! Concatenating local runs and scanning unmarked strings. A via may
    have length zero when the scanned word is empty. -/
set_option autoImplicit false
namespace BBZ.Binary
open Letter

def Via (a b : Cfg) := ∃ t, Travel a b t
variable {a b c x : Cfg} {d' q : Nat} {l r u v : Word} {w : Letter}
theorem Trip.via (h : Trip a b) : Via a b := by
  obtain ⟨t,_,p⟩ := h; exact ⟨t,p⟩
theorem Via.refl (a : Cfg) : Via a a := ⟨_,.nil⟩
theorem Via.trans (h : Via a b) (k : Via b c) : Via a c := by
  obtain ⟨_,p⟩ := h; obtain ⟨_,r⟩ := k; exact ⟨_,p.chain r⟩
theorem Via.ends (h : Via a b) (k : Finish b d') : Finish a d' := by
  obtain ⟨t,p⟩ := h
  obtain ⟨u,l,c,r,e⟩ := k
  exact ⟨t+u,by omega,c,p.chain r,e⟩
theorem Via.start (h : Via x b) (e : a = x) (k : Via b c) : Via a c :=
  e.symm ▸ h.trans k
theorem Via.eq (h : a = b) : Via a b := h ▸ Via.refl a

theorem padL (q l r) : atPort q (d::l) r = atPort q l r := by
  simp only [atPort,view,bits,List.flatMap_cons,List.reverse_append,Focus.cfg,stuff_append]
  rfl

theorem padR (q l r) : atPort q l (r++[d]) = atPort q l r := by
  simp only [atPort,view,bits,List.flatMap_append,Focus.cfg,stuff_append]
  rfl

theorem padR0 (q l) : atPort q l [d] = atPort q l [] := rfl
theorem padR00 (q l) : atPort q l [d,d] = atPort q l [] := rfl

macro "syncTape" : tactic => `(tactic|
  (simp only [List.append_assoc,List.append_nil,List.nil_append,List.cons_append,
    padL,padR0,padR00,padR] <;> try rfl))
macro "walk " p:term : tactic => `(tactic|
  (refine Via.start $p ?_ ?_; · syncTape))
macro "window " p:term : tactic => `(tactic|
  (refine Via.start (Trip.via $p) ?_ ?_; · syncTape))
macro "arrive" : tactic => `(tactic| (apply Via.eq; syncTape))

def Digit (w : Letter) := w = z ∨ w = o
def Plain (u : Word) := ∀ w ∈ u, Digit w
@[simp] theorem digit_z : Digit z := .inl rfl
@[simp] theorem digit_o : Digit o := .inr rfl
@[simp] theorem empty_plain : Plain [] := by intro x h; cases h
@[simp] theorem plain_cons : Plain (w::u) ↔ Digit w ∧ Plain u :=
  List.forall_mem_cons
@[simp] theorem plain_append : Plain (u++v) ↔ Plain u ∧ Plain v := by
  simp [Plain,or_imp,forall_and]
theorem Plain.head (b : Plain (w::u)) : Digit w := (plain_cons.mp b).1
theorem Plain.tail (b : Plain (w::u)) : Plain u := (plain_cons.mp b).2
theorem Plain.cat (b : Plain u) (c : Plain v) : Plain (u++v) := plain_append.mpr ⟨b,c⟩

def GoesR (q : Nat) (a : Letter) := ∀ L R : Word,
  Trip (atPort q (L++[]) ([a]++R)) (atPort q (L++[a]) ([]++R))
def GoesL (q : Nat) (a : Letter) := ∀ L R : Word,
  Trip (atPort q (L++[a]) ([]++R)) (atPort q (L++[]) ([a]++R))

theorem rightScan (g : GoesR q z) (f : GoesR q o) (hu : Plain u) (l r) :
    Via (atPort q l (u++r)) (atPort q (l++u) r) := by
  induction u generalizing l with
  | nil => arrive
  | cons x u ih =>
    have e : GoesR q x := by rcases hu.head with rfl|rfl; exact g; exact f
    window (e l (u++r))
    walk (ih hu.tail (l++[x]))
    arrive

theorem leftScan (g : GoesL q z) (f : GoesL q o) (hu : Plain u) (l r) :
    Via (atPort q (l++u) r) (atPort q l (u++r)) := by
  induction u generalizing l with
  | nil => arrive
  | cons x u ih =>
    have e : GoesL q x := by rcases hu.head with rfl|rfl; exact g; exact f
    walk (ih hu.tail (l++[x]))
    window (e l (u++r))
    arrive

theorem scanB (hu : Plain u) (l r : Word) :
    Via (atPort B l (u++r)) (atPort B (l++u) r) :=
  rightScan Win.B_z Win.B_o hu l r
theorem scanCZ_FIND (hu : Plain u) (l r : Word) :
    Via (atPort CZ_FIND l (u++r)) (atPort CZ_FIND (l++u) r) :=
  rightScan Win.CZ_FIND_z Win.CZ_FIND_o hu l r
theorem scanES (hu : Plain u) (l r : Word) :
    Via (atPort ES l (u++r)) (atPort ES (l++u) r) :=
  rightScan Win.ES_z Win.ES_o hu l r
theorem scanKY_FIND (hu : Plain u) (l r : Word) :
    Via (atPort KY_FIND l (u++r)) (atPort KY_FIND (l++u) r) :=
  rightScan Win.KY_FIND_z Win.KY_FIND_o hu l r
theorem scanSHL_RET (hu : Plain u) (l r : Word) :
    Via (atPort SHL_RET l (u++r)) (atPort SHL_RET (l++u) r) :=
  rightScan Win.SHL_RET_z Win.SHL_RET_o hu l r
theorem scanCZ_C0 (hu : Plain u) (l r : Word) :
    Via (atPort CZ_C0 (l++u) r) (atPort CZ_C0 l (u++r)) :=
  leftScan Win.CZ_C0_z Win.CZ_C0_o hu l r
theorem scanCZ_C1 (hu : Plain u) (l r : Word) :
    Via (atPort CZ_C1 (l++u) r) (atPort CZ_C1 l (u++r)) :=
  leftScan Win.CZ_C1_z Win.CZ_C1_o hu l r
theorem scanF (hu : Plain u) (l r : Word) :
    Via (atPort F (l++u) r) (atPort F l (u++r)) :=
  leftScan Win.F_z Win.F_o hu l r
theorem scanREW (hu : Plain u) (l r : Word) :
    Via (atPort REW (l++u) r) (atPort REW l (u++r)) :=
  leftScan Win.REW_z Win.REW_o hu l r

end BBZ.Binary
