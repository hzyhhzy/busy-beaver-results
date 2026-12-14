import Machine

/-! A bounded word calculation lifts to an actual run with arbitrary
    infinite blank-ended tapes outside the window. The simulator returns
    none before it could read a bit outside the given window. -/
set_option autoImplicit false
namespace BBZ.Binary

inductive Letter where
  | d | z | o | h
  deriving DecidableEq, Repr
open Letter
abbrev Word := List Letter
def bits1 : Letter → List Bool
  | d => [false,false]
  | z => [true,true]
  | o => [true,false]
  | h => [false,true]
def bits (w : Word) := w.flatMap bits1
def stuff : List Bool → Nat → Nat
  | [], n => n
  | b::bs, n => push b.toNat (stuff bs n)

theorem stuff_append (a b : List Bool) (k) :
    stuff (a++b) k = stuff a (stuff b k) := by
  induction a with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append,stuff,ih]

structure Focus where
  q : Nat
  right : Bool
  l : List Bool
  r : List Bool
  deriving DecidableEq, Repr

def Focus.cfg (s : Focus) (l r : Nat) : Cfg :=
  if s.right then ⟨s.q,stuff s.l l,stuff s.r r⟩
  else leftView s.q (stuff s.l l) (stuff s.r r)

theorem Focus.state (s : Focus) (l r) : (s.cfg l r).q = s.q := by
  unfold cfg; split <;> rfl

def write (q : Nat) (l r : List Bool) (b : Bool) : Focus :=
  let o := slotAt 208 code q b.toNat
  let bit := o%2 == 1
  if o/2%2 = 1 then ⟨o/4,true,bit::l,r⟩ else ⟨o/4,false,l,bit::r⟩

def shift : Focus → Option Focus
  | ⟨q,true,l,b::r⟩ => if q < 208 then some (write q l r b) else none
  | ⟨q,false,b::l,r⟩ => if q < 208 then some (write q l r b) else none
  | _ => none

def simulate : Nat → Focus → Option Focus
  | 0, s => some s
  | t+1, s => (shift s).bind (simulate t)

theorem rem_bit (n : Nat) : (n%2 == 1).toNat = n%2 := by
  have : n%2 = 0 ∨ n%2 = 1 := by omega
  rcases this with a|a <;> rw [a] <;> rfl

theorem write_eq (q l r b) (x y) :
    (write q l r b).cfg x y =
    act (slotAt 208 code q b.toNat) (stuff l x) (stuff r y) := by
  unfold write act
  dsimp only
  split <;> simp [Focus.cfg,stuff,rem_bit]

theorem shift_ok {s t} (step : shift s = some t) (x y) :
    Travel (s.cfg x y) (t.cfg x y) 1 := by
  have eq (b : Bool) : b.toNat < 2 := by cases b <;> decide
  rcases s with ⟨q,_|_,l,r⟩
  · cases l with
    | nil => cases step
    | cons b l =>
      simp only [shift] at step
      split at step
      · cases step
        apply Trace.one
        · rw [Focus.state]; assumption
        · rw [write_eq,tick]
          simp only [Focus.cfg,Bool.false_eq_true,if_false,leftView,stuff,push_div (eq b),
            push_mod (eq b)]
      · cases step
  · cases r with
    | nil => cases step
    | cons b r =>
      simp only [shift] at step
      split at step
      · cases step
        apply Trace.one
        · rw [Focus.state]; assumption
        · rw [write_eq,tick]
          simp only [Focus.cfg,if_true,stuff,push_div (eq b),push_mod (eq b)]
      · cases step

theorem simulate_ok {s t k} (check : simulate k s = some t) (x y) :
    Travel (s.cfg x y) (t.cfg x y) k := by
  induction k generalizing s with
  | zero =>
    simp only [simulate,Option.some.injEq] at check
    subst t; exact .nil
  | succ k ih =>
    rw [simulate] at check
    cases e : shift s with
    | none => simp [e] at check
    | some u =>
      simp only [e,Option.bind_some] at check
      rw [Nat.add_comm]
      exact (shift_ok e x y).chain (ih check)

-- Global state numbers of the logical ports.
def B : Nat := 151
def CZ_C0 : Nat := 133
def CZ_C1 : Nat := 153
def CZ_FIND : Nat := 154
def D0 : Nat := 157
def E : Nat := 165
def ES : Nat := 147
def F : Nat := 167
def KY_FIND : Nat := 169
def KZ_WIPE : Nat := 135
def REW : Nat := 152
def SHL0 : Nat := 173
def SHL1 : Nat := 160
def SHL_RET : Nat := 138
def VAR : Nat := 148

def rightward (q : Nat) : Bool := ![CZ_C0,CZ_C1,F,REW,SHL0,SHL1].contains q
def view (q : Nat) (l r : Word) := Focus.mk q (rightward q) (bits l).reverse (bits r)
def atPort (q : Nat) (l r : Word) := (view q l r).cfg 0 0

theorem surround (q : Nat) (L R l r : Word) :
    atPort q (L++l) (r++R) = (view q l r).cfg (stuff (bits L).reverse 0) (stuff (bits R) 0) := by
  unfold atPort view Focus.cfg
  dsimp only
  simp only [bits,List.flatMap_append,List.reverse_append,stuff_append]
  try rfl

theorem win {q t : Nat} {l r a b : Word} (k)
    (h : simulate (k+1) (view q l r) = some (view t a b)) (L R : Word) :
    Trip (atPort q (L++l) (r++R)) (atPort t (L++a) (b++R)) := by
  rw [surround,surround]
  exact ⟨k+1,Nat.zero_lt_succ _,simulate_ok h _ _⟩

theorem win_halt {q : Nat} {l r : Word} (k d) (lt : d < k)
    (h : (simulate k (view q l r)).map Focus.q = some 208) (L R : Word) :
    Finish (atPort q (L++l) (r++R)) d := by
  cases a : simulate k (view q l r) with
  | none => simp [a] at h
  | some t =>
    simp only [a,Option.map_some,Option.some.injEq] at h
    rw [surround]
    exact ⟨k,lt,_,simulate_ok a _ _,by rw [Focus.state,h]; exact Nat.le_refl _⟩

end BBZ.Binary
