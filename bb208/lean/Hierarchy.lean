import Accelerate

/-! Fast-growing hierarchy for the ordered call trees. Each child comes
    with its final node. Returns precede the growth children, and a
    fundamental sequence takes all returns and the first m growth
    children. List order and repetitions are significant. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section
open Classical

abbrev NFun := Nat → Nat
abbrev Family := Node → NFun → NFun

def kids (s : Node) (m : Nat) := returns s.tab ++ shoots s m
theorem isChild {s y : Node} {m} (h : y ∈ kids s m) : Child y s := by
  rcases List.mem_append.mp h with a|b
  · exact ret_rel a
  · exact grow_rel b

def runList (t : Family) (L : List Node) (f : NFun) : NFun :=
  L.foldl (fun g s => t s g) f

def action (s : Node) (t : Family) (g : NFun) (m : Nat) :=
  iter (fun x => runList t (kids s x) g x) m m

def subtree (s : Node) (ok : Good s) : NFun → NFun :=
  Acc.rec (motive:=fun _ _ => NFun → NFun)
    (fun s _ prev => action s (fun y => if e : Child y s then prev y e else id)) ok

def transform (s : Node) : NFun → NFun := if ok : Good s then subtree s ok else id
abbrev fold := runList transform

/-- At the limit of the trees, n selects the complete nth root subtree. -/
def limitFunction (n : Nat) := transform ⟨n,[]⟩ Nat.succ n
def successorFunction (n : Nat) := iter limitFunction n n

variable {s : Node} {L R : List Node} {g u : NFun} {m n j : Nat}

theorem runList_congr {a b : Family} (eq : ∀ s ∈ L, a s = b s) (g) :
    runList a L g = runList b L g := by
  induction L generalizing g with
  | nil => rfl
  | cons s L ih =>
    change runList a L (a s g) = runList b L (b s g)
    rw [eq s (.head _)]
    exact ih (fun y hy => eq y (.tail _ hy)) _

theorem transform_eq (ok : Good s) (g m) :
    transform s g m = iter (fun x => fold (kids s x) g x) m m := by
  cases ok with
  | intro _ a =>
    let t : Family := fun y => if e : Child y s then subtree y (a y e) else id
    have prev (y : Node) (e : Child y s) : t y = transform y := by
      rw [transform,dif_pos (a y e)]; simp [t,e]
    have eq : transform s = action s t := by
      rw [transform,dif_pos (Acc.intro s a)]; rfl
    have p : (fun x => runList t (kids s x) g x) = (fun x => fold (kids s x) g x) := by
      funext x
      exact congrFun (runList_congr (b:=transform) (fun y h => prev y (isChild h)) g) _
    rw [eq,action,p]

theorem fold_cons (s L g) : fold (s::L) g = fold L (transform s g) := rfl
theorem fold_append (L R g) : fold (L++R) g = fold R (fold L g) := List.foldl_append

/-- A subtree transforms the function at the cut before it into that
    at the cut just after it. This is the stack equation for U(AX). -/
theorem after_last (ok : Good s) (L m) :
    fold (L++[s]) Nat.succ m =
      iter (fun x => fold (L++kids s x) Nat.succ x) m m := by
  simp only [fold_append]
  exact transform_eq ok _ _

theorem concat_len {α β : Type} {l : List α} (f : α → List β)
    (h : ∀ t ∈ l, (f t).length ≤ n) : (l.flatMap f).length ≤ l.length*n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm]
    exact Nat.add_le_add (ih (fun y hy => h y (.tail _ hy))) (h a (.head _))

theorem returns_len {A : Tab} (a : Legal A) :
    (returns A).length ≤ A.length * A.length := by
  apply concat_len
  intro r hr
  obtain ⟨i,hi,rfl⟩ := mem_cell hr
  have d := (a.fits hi).shorter
  have t : (oneRow A (cell A i)).length ≤
      (List.range (cell A i).src.length).length * 1 := by
    unfold oneRow
    apply concat_len
    intro j _
    split <;> simp
  simp only [List.length_range,Nat.mul_one] at t
  omega

theorem shoots_len (s : Node) (n) : (shoots s n).length ≤ n := by
  rcases s with ⟨(_|k),A⟩ <;> simp [shoots]

theorem kids_len (a : Legal s.tab) (m) :
    (kids s m).length ≤ s.tab.length*s.tab.length+m := by
  rw [kids,List.length_append]
  exact Nat.add_le_add (returns_len a) (shoots_len _ _)

end
end BBZ.Fast
