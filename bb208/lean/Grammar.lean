import Printer

/-! Correctness rules for the writer. The path c records pending
    branches. Returning in state 1 discards a finished right branch,
    or switches a left branch to its right sibling and emits a one.
    The bound k counts consecutive pending left branches. -/
set_option autoImplicit false
namespace BBZ.Printer
open Binary

variable {q p t k j : Nat} {c u v : Tape} {b : Bool}

theorem go {o} (live : q < 208) (eq : slotAt 208 code q b.toNat = o) (l r) :
    Via ⟨q,l,push b.toNat r⟩ (act o l r) := by
  have small : b.toNat < 2 := by cases b <;> decide
  apply Trip.via
  apply Trip.one live
  simp only [tick,push_mod small,push_div small,eq]

theorem back {o} (live : q < 208) (eq : slotAt 208 code q b.toNat = o) (l r) :
    Via (leftView q (push b.toNat l) r) (act o l r) := by
  have small : b.toNat < 2 := by cases b <;> decide
  unfold leftView
  rw [push_div small,push_mod small]
  exact go live eq _ _

theorem Ready.down (z : Ready q c) (live : q < 208)
    (eq : slotAt 208 code q b.toNat = left b.toNat p) : Ready p (b::c) := by
  intro l out
  rw [base_cons]
  apply (z _ _).trans
  have e := back live eq l (args c out)
  cases b <;> simpa only [act,left,show Bool.toNat false = 0 from rfl,
    show Bool.toNat true = 1 from rfl,if_neg (by omega : (4*p+0)/2%2 ≠ 1),
    if_neg (by omega : (4*p+1)/2%2 ≠ 1), show (4*p+0)/4 = p by omega,
    show (4*p+1)/4 = p by omega, show (4*p+0)%2 = 0 by omega, show (4*p+1)%2 = 1 by omega,
    args,stuff] using e

theorem pulse (z : Ready q c) (a : Clear c k) (live : q < 208)
    (eq : slotAt 208 code q 0 = right 1 (send b)) (out : Tape) :
    Via (base 0 c out) (base 1 c (out++[b])) := by
  apply (z 0 out).trans
  apply Via.trans _ (emit a b out)
  have e := back (b:=false) live eq 0 (args c out)
  cases b <;> exact e

def result (c out : Tape) : Cfg := ⟨1,0,args c out⟩

theorem pop (c out : Tape) : Via (result (true::c) out) (result c out) :=
  go (b:=true) (q:=1) (o:=right 0 1) (by decide) rfl 0 (args c out)

theorem mid (a : Clear c k) (out : Tape) :
    Via (result (false::c) out) (base 1 c (out++[true])) := by
  apply Via.trans _ (emit a true out)
  exact go (b:=false) (q:=1) (o:=right 1 139) (by decide) rfl 0 (args c out)

/-- Starting on an empty branch, emit the word and report completion.
    The separator following it is the responsibility of the parent. -/
def Builds (q k : Nat) (u : Tape) := ∀ c, Ready q c → Clear c k →
    ∀ out, Via (base 0 c out) (result c (out++u))

theorem Builds.allow (g : Builds q j u) (bound : j ≤ k) : Builds q k u :=
  fun c r h => g c r (h.weaken bound)

theorem terminal (live : q < 208) (e : slotAt 208 code q 0 = right 1 (send b))
    (f : slotAt 208 code q 1 = right 0 1) : Builds q 0 [b] := by
  intro c z a out
  apply (pulse z a live e out).trans
  apply (z _ _).trans
  exact back (b:=true) live f 0 _

theorem leading (live : q < 208) (e : slotAt 208 code q 0 = right 1 134)
    (f : slotAt 208 code q 1 = left 1 p) (g : Builds p 4 v) :
    Builds q 0 (false::v) := by
  intro c z a out
  have d := g _ (z.down (b:=true) live f) a.one (out++[false])
  rw [base_cons,List.append_assoc] at d
  exact (pulse (b:=false) z a live e _).trans (d.trans (pop _ _))

theorem branch (live : q < 208) (e : slotAt 208 code q 0 = left 0 p)
    (f : slotAt 208 code q 1 = left 1 t) (x : Builds p k u) (y : Builds t 4 v) :
    Builds q (k+1) (u++true::v) := by
  intro c z a out
  have l := x _ (z.down (b:=false) live e) a.zero out
  have r := y _ (z.down (b:=true) live f) a.one ((out++u)++[true])
  rw [base_cons] at l r
  have h := l.trans ((mid a _).trans (r.trans (pop _ _)))
  simp only [List.append_assoc,List.cons_append,List.nil_append] at h
  exact h

theorem bootFirst : Via blank (base 0 [true] [false]) := by
  have start : Via blank ⟨134,1,0⟩ :=
    go (b:=false) (q:=0) (o:=right 1 134) (by decide) rfl 0 0
  exact start.trans ((cross false 1 0).trans (bounce false _ []))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem finishWriter (r) :
    Via ⟨1,0,stuff (true::zeros 6) (push 1 r)⟩ ⟨157,0,push 1 r⟩ := by
  exact move (a:=⟨1,true,zeros 3,true :: zeros 6 ++ [true]⟩)
    (b:=⟨157,true,zeros 10,[true]⟩) 37 rfl 0 r

theorem runWriter (z : Builds 132 4 u) :
    Via blank ⟨157,0,paint (false::u)⟩ := by
  apply bootFirst.trans
  apply (z _ ready Clear.start [false]).trans
  exact finishWriter (push 0 (paint u))

end BBZ.Printer
