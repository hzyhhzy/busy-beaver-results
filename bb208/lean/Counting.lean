import Access

/-! F on a state is the initial counter plus the number of calls, including
    the final call itself. Only the values on accessible states will be used. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open Classical

def oneRow (A : Tab) (r : Row) : List Node :=
  (List.range r.src.length).flatMap fun i => if Passes r i then [backTo A r i] else []
def returns (A : Tab) := A.flatMap (oneRow A)
def shoots : Node → Nat → List Node
  | ⟨0,_⟩,_ => []
  | ⟨k+1,A⟩,b => (List.range b).map (dropTo k A)
variable {S c : Node} {A : Tab} {r : Row} {h n m i j : Nat}

theorem mem_one : c ∈ oneRow A r ↔ ∃ i, Passes r i ∧ c = backTo A r i := by
  rw [oneRow,List.mem_flatMap]
  constructor
  · rintro ⟨i,_,h⟩
    split at h
    · exact ⟨i,by assumption,List.mem_singleton.mp h⟩
    · cases h
  · rintro ⟨i,p,rfl⟩
    exact ⟨i,List.mem_range.mpr p.1,by rw [if_pos p]; simp⟩

theorem mem_returns : c ∈ returns A ↔ ∃ r ∈ A, ∃ i, Passes r i ∧ c = backTo A r i := by
  simp only [returns,List.mem_flatMap,mem_one]
theorem mem_return (hr : r ∈ A) (p : Passes r i) : backTo A r i ∈ returns A :=
  mem_returns.mpr ⟨r,hr,i,p,rfl⟩

theorem ret_rel (p : c ∈ returns S.tab) : Child c S := by
  cases S
  obtain ⟨r,hr,i,ok,rfl⟩ := mem_returns.mp p
  exact .ret hr ok

theorem grow_rel (p : c ∈ shoots S n) : Child c S := by
  rcases S with ⟨(_|k),A⟩
  · cases p
  · obtain ⟨j,_,rfl⟩ := List.mem_map.mp p
    exact .lower j

def evalList (f : Node → Nat → Nat) (xs : List Node) (m : Nat) : Nat :=
  xs.foldl (fun x s => f s x) m

def recur (s : Node) (f : Node → Nat → Nat) (m : Nat) : Nat :=
  let b := evalList f (returns s.tab) m
  evalList f (shoots s b) b + 1

def tally (s : Node) (a : Good s) : Nat → Nat :=
  Acc.rec (motive:=fun _ _ => Nat → Nat)
    (fun s _ prev => recur s (fun c => if e : Child c s then prev c e else id)) a

def F (s : Node) : Nat → Nat := if a : Good s then tally s a else id

theorem evalList_congr {f g : Node → Nat → Nat} {xs : List Node}
    (e : ∀ c ∈ xs, f c = g c) (m : Nat) : evalList f xs m = evalList g xs m := by
  induction xs generalizing m with
  | nil => rfl
  | cons a xs ih =>
    change evalList f xs (f a m) = evalList g xs (g a m)
    rw [e a (.head _)]
    exact ih (fun c h => e c (.tail _ h)) _

abbrev sweep := evalList F
def between (s : Node) (m : Nat) := sweep (returns s.tab) m

theorem F_eq (ok : Good S) (m : Nat) :
    F S m = sweep (shoots S (between S m)) (between S m) + 1 := by
  cases ok with
  | intro _ a =>
    let f := fun c => if e : Child c S then tally c (a c e) else id
    have old (c : Node) (e : Child c S) : f c = F c := by
      rw [F,dif_pos (a c e)]; simp [f,e]
    have base : F S = recur S f := by rw [F,dif_pos (Acc.intro S a)]; rfl
    rw [base]
    unfold recur
    rw [evalList_congr (g:=F) (fun c hc => old c (ret_rel hc))]
    exact congrArg (·+1) (evalList_congr (g:=F) (fun c hc => old c (grow_rel hc)) _)

@[simp] theorem sweep_nil (m) : sweep [] m = m := rfl
@[simp] theorem sweep_cons (s xs m) : sweep (s::xs) m = sweep xs (F s m) := rfl
theorem sweep_append (xs ys m) :
    sweep (xs++ys) m = sweep ys (sweep xs m) := List.foldl_append
@[simp] theorem between_nil (h m) : between ⟨h,[]⟩ m = m := rfl
def B (h : Nat) := F ⟨h,[]⟩ 2

end
end BBZ
