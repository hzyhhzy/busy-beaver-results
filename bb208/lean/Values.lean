import Return

/-! Accessibility of free return is proved by interpreting each level as a
collection of predicates on states with just their lower-level assignments. -/
set_option autoImplicit false
namespace BBZ
noncomputable section

structure Node where
  ht : Nat
  tab : Tab

def retTab (A : Tab) (r : Row) (i : Nat) : Tab :=
  glue r.src A (move r.src r.f i)

def backTo (A : Tab) (r : Row) (i : Nat) : Node := ⟨r.k,retTab A r i⟩
def dropTo (k : Nat) (A : Tab) (j : Nat) : Node := ⟨k,grow k A j⟩

def Passes (r : Row) (i : Nat) : Prop := i < r.src.length ∧ Home r.src i ∧ r.f i = i
instance (r i) : Decidable (Passes r i) := by unfold Passes; infer_instance

inductive Child : Node → Node → Prop where
  | ret {A : Tab} {h : Nat} {r : Row} {i : Nat} (a : r ∈ A) (b : Passes r i) :
      Child (backTo A r i) ⟨h,A⟩
  | lower {A : Tab} {k : Nat} (j : Nat) : Child (dropTo k A j) ⟨k+1,A⟩

theorem Child.legal {c s : Node} (rel : Child c s) (a : Legal s.tab) : Legal c.tab := by
  cases rel with
  | ret e b => exact (a.gate e b.1 b.2.1 b.2.2).legal
  | lower j => exact a.grow _ j

abbrev Good (s : Node) := Acc Child s

def Obj (r : Nat) : Type :=
  Node → (∀ k, k < r → Nat → Obj k) → Prop
termination_by r

abbrev Lower (r : Nat) := ∀ k, k < r → Nat → Obj k
abbrev Box := ∀ k, Obj k
abbrev Val := Nat → Box
variable {r i j : Nat} {A B : Tab} {α β : Val} {S : Node}

theorem objEq (r) : Obj r = (Node → Lower r → Prop) := by
  change Obj r = (Node → (∀ k, k < r → Nat → Obj k) → Prop)
  exact Obj.eq_def r

def makeObj (P : Node → Lower r → Prop) : Obj r := cast (objEq r).symm P
def holds (x : Obj r) : Node → Lower r → Prop := cast (objEq r) x

@[simp] theorem holds_make (P : Node → Lower r → Prop) : holds (makeObj P) = P := by
  simp [holds,makeObj]

def emptyBox : Box := fun _ => makeObj fun _ _ => False
def piece (r : Nat) (A : Tab) (α : Val) : Lower r :=
  fun k _ i => if i < A.length ∧ level A i = k then α i k else emptyBox k

def Tr (S : Node) (α : Val) : Prop :=
  ∀ i, i < S.tab.length → Home S.tab i →
    holds (α i (level S.tab i)) S (piece (level S.tab i) S.tab α)

def Checks (a : Row) (α : Val) :=
  Good ⟨a.k,a.src⟩ ∧ Tr ⟨a.k,a.src⟩ (α ∘ a.f)

def Match (A : Tab) (α β : Val) : Prop :=
  ∀ i, i < A.length → α i (level A i) = β i (level A i)
theorem Match.piece (m : Match A α β) (r) :
    BBZ.piece r A α = BBZ.piece r A β := by
  funext k l i
  unfold BBZ.piece
  split
  · rename_i h
    rw [←h.2]
    exact m i h.1
  · rfl

theorem Tr.change (h : Tr S α) (m : Match S.tab α β) : Tr S β := by
  intro i hi isH
  rw [←m i hi,←m.piece]
  exact h i hi isH

theorem Checks.change {a : Row} (c : Checks a α)
    (m : Match a.src (α ∘ a.f) (β ∘ a.f)) : Checks a β :=
  ⟨c.1,c.2.change m⟩
theorem Checks.congr {a : Row} (c : Checks a α)
    (m : ∀ j, j < a.src.length → α (a.f j) = β (a.f j)) : Checks a β :=
  c.change (fun j hj => congrFun (m j hj) _)

theorem piece_eq {r : Nat} (eq : piece r A α = piece r A β)
    (hi : i < A.length) (lt : level A i < r) :
    α i (level A i) = β i (level A i) := by
  simpa only [piece,hi,and_self,if_true] using congrFun (congrFun (congrFun eq _ ) lt) i

end
end BBZ
