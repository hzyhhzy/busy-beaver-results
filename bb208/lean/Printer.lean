import Scans

/-! A letter at the right is always the pair 1b. States 147 and 154
    cross the previously emitted letters, append 10 or 11, then return
    through the same letters in state 133. -/
set_option autoImplicit false
namespace BBZ.Printer
open Binary
abbrev Tape := List Bool
def zeros (i : Nat) : Tape := List.replicate i false
def feed (b : Bool) := if b then 154 else 147
def send (b : Bool) := if b then 139 else 134

def paint : Tape → Nat
  | [] => 0
  | b::t => push 1 (push b.toNat (paint t))

theorem move {a b} (k) (step : simulate k a = some b) (l r) :
    Via (a.cfg l r) (b.cfg l r) := ⟨_,simulate_ok step l r⟩

theorem copyRight (b x : Bool) (l r) :
    Via ⟨feed b,l,push 1 (push x.toNat r)⟩ ⟨feed b,push x.toNat (push 1 l),r⟩ := by
  exact move (a:=⟨feed b,true,[],[true,x]⟩) (b:=⟨feed b,true,[x,true],[]⟩)
    2 (by cases b <;> cases x <;> rfl) l r

theorem copyLeft (x : Bool) (l r) :
    Via (leftView 133 (push x.toNat (push 1 l)) r)
        (leftView 133 l (push 1 (push x.toNat r))) :=
  move (a:=⟨133,false,[x,true],[]⟩) (b:=⟨133,false,[],[true,x]⟩)
    2 (by cases x <;> rfl) l r

theorem first (b : Bool) (l) : Via ⟨feed b,l,0⟩ (leftView 133 l (paint [b])) := by
  cases b
  · exact move (a:=⟨147,true,[],zeros 2⟩) (b:=⟨133,false,[],[true,false]⟩) 3 rfl l 0
  · exact move (a:=⟨154,true,[],zeros 3⟩) (b:=⟨133,false,[],[true,true,false]⟩) 9 rfl l 0

theorem bounce (b : Bool) (l) (t : Tape) :
    Via ⟨feed b,l,paint t⟩ (leftView 133 l (paint (t++[b]))) := by
  induction t generalizing l with
  | nil => exact first b _
  | cons x t ih =>
    exact (copyRight b x l (paint t)).trans
      ((ih _).trans (copyLeft x _ (paint (t++[b]))))

/-- The controller and the stored output are separated by six blank cells. -/
theorem cross (b : Bool) (l r) :
    Via ⟨send b,l,stuff (zeros 6) r⟩ ⟨feed b,stuff (zeros 6) l,r⟩ :=
  move (a:=⟨send b,true,[],zeros 6⟩) (b:=⟨feed b,true,zeros 6,[]⟩)
    6 (by cases b <;> rfl) l r

theorem passZeros (b : Bool) (i) (h : i ≤ 4) (l r) :
    Via ⟨send b,l,stuff (zeros i ++ [true]) r⟩
        ⟨send b,stuff (zeros i ++ [true]).reverse l,r⟩ := by
  let n := if (b && i == 1) || (!b && i == 3) then i+3 else i+1
  apply move (a:=⟨send b,true,[],zeros i ++ [true]⟩)
    (b:=⟨send b,true,(zeros i ++ [true]).reverse,[]⟩) n _ l r
  have e : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by omega
  rcases e with rfl|rfl|rfl|rfl|rfl <;> cases b <;> rfl

def Clear (c : Tape) (k : Nat) := ∀ i, i ≤ k → ∀ b l r,
  Via ⟨send b,l,stuff (zeros i ++ c) r⟩
    ⟨send b,stuff (zeros i ++ c).reverse l,r⟩

variable {k j : Nat} {c : Tape}
theorem Clear.start : Clear [true] 4 := fun i h b l r => passZeros b i h l r
theorem Clear.weaken (z : Clear c k) (h : j ≤ k) : Clear c j :=
  fun i l => z i (Nat.le_trans l h)
theorem Clear.zero (z : Clear c (k+1)) : Clear (false::c) k := by
  intro i h
  rw [show zeros i ++ false::c = zeros (i+1) ++ c by
    simp [zeros,List.replicate_succ']]
  exact z (i+1) (Nat.succ_le_succ h)
theorem Clear.one (z : Clear c k) : Clear (true::c) 4 := by
  intro i h b l r
  rw [show zeros i ++ true::c = (zeros i ++ [true]) ++ c by simp,
      stuff_append,List.reverse_append,stuff_append (List.reverse c)]
  exact (passZeros b i h _ _).trans (z 0 (Nat.zero_le _) b _ _)

def base (l : Nat) (c out : Tape) :=
  leftView 133 (stuff (zeros 6) (stuff c.reverse l)) (paint out)
def args (c out : Tape) := stuff c (stuff (zeros 6) (paint out))
def Ready (q : Nat) (c : Tape) := ∀ l out,
  Via (base l c out) (leftView q l (args c out))

theorem base_cons (l c out) (b : Bool) :
    base l (b::c) out = base (push b.toNat l) c out := by
  simp [base,List.reverse_cons,stuff_append,stuff]

theorem ready : Ready 132 [true] := by
  intro l out
  exact move (a:=⟨133,false,zeros 6 ++ [true],[]⟩)
    (b:=⟨132,false,[],true::zeros 6⟩) 7 rfl l (paint out)

theorem emit (a : Clear c k) (b : Bool) (out : Tape) :
    Via ⟨send b,1,args c out⟩ (base 1 c (out++[b])) :=
  (a 0 (Nat.zero_le _) b _ _).trans ((cross b _ _).trans (bounce b _ _))

end BBZ.Printer
