import Hierarchy

/-! The Kleene–Brouwer order of the actual call paths. Paths are child
    indices. Equal node data at distinct positions remain distinct. -/
set_option autoImplicit false
namespace BBZ.Paths
open Fast
noncomputable section
variable {s y z u : Node} {i j k n m : Nat} {p q v : List Nat}

def Before : List Nat → List Nat → Prop
  | [], _ => False
  | _::_, [] => True
  | i::p, j::q => i < j ∨ i = j ∧ Before p q

theorem Before.irrefl (p : List Nat) : ¬ Before p p := by
  induction p with
  | nil => exact id
  | cons _ _ ih => simp [Before,ih]

theorem Before.cases (p q : List Nat) : Before p q ∨ p = q ∨ Before q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [Before]
  | cons i p ih =>
    cases q with
    | nil => exact Or.inl trivial
    | cons j q =>
      rcases Nat.lt_trichotomy i j with e|rfl|e
      · exact .inl (.inl e)
      · rcases ih q with h|rfl|h
        · exact .inl (.inr ⟨rfl,h⟩)
        · exact .inr (.inl rfl)
        · exact .inr (.inr (.inr ⟨rfl,h⟩))
      · exact .inr (.inr (.inl e))

theorem Before.trans (a : Before p q) (b : Before q v) : Before p v := by
  induction p generalizing q v with
  | nil => contradiction
  | cons i p ih =>
    cases q with
    | nil => contradiction
    | cons j q =>
      cases v with
      | nil => trivial
      | cons k v =>
        rcases a with l|⟨rfl,r⟩ <;> rcases b with m|⟨rfl,t⟩
        · exact .inl (Nat.lt_trans l m)
        · exact .inl l
        · exact .inl m
        · exact .inr ⟨rfl,ih r t⟩

theorem earlier (p : List Nat) (i) : Before (p++[i]) p := by
  induction p with
  | nil => trivial
  | cons j p h => exact .inr ⟨rfl,h⟩

/-- Union of the finite lists used at all fundamental-sequence inputs. -/
def Index (s : Node) (i : Nat) (y : Node) : Prop := ∃ m, (kids s m)[i]? = some y

theorem Index.child (l : Index s i y) : Child y s := by
  obtain ⟨m,e⟩ := l
  exact isChild (List.mem_of_getElem? e)

theorem Index.full (l : Child y s) : ∃ i, Index s i y := by
  have t : ∃ m, y ∈ kids s m := by
    cases l with
    | ret h b => exact ⟨0,List.mem_append_left _ (mem_return h b)⟩
    | lower j =>
      exact ⟨j+1,List.mem_append_right _ (List.mem_map.mpr
        ⟨j,List.mem_range.mpr (Nat.lt_succ_self _),rfl⟩)⟩
  obtain ⟨m,e⟩ := t
  obtain ⟨i,b,h⟩ := List.mem_iff_getElem.mp e
  exact ⟨i,m,(List.getElem?_eq_getElem b).trans (congrArg some h)⟩

theorem longer (l : m ≤ n) (e : (kids s m)[i]? = some y) : (kids s n)[i]? = some y := by
  have b : i < (kids s m).length := (List.getElem?_eq_some_iff.mp e).choose
  obtain ⟨u,hu⟩ := shoots_add s l
  have v : kids s n = kids s m ++ u := by rw [kids,hu,kids,List.append_assoc]
  rwa [v,List.getElem?_append_left b]

theorem Index.unique (a : Index s i y) (b : Index s i z) : y = z := by
  obtain ⟨m,e⟩ := a
  obtain ⟨n,f⟩ := b
  rcases Nat.le_total m n with l|l
  · exact Option.some.inj ((longer l e).symm.trans f)
  · exact Option.some.inj (e.symm.trans (longer l f))

inductive Located : Node → List Nat → Node → Prop where
  | here {s : Node} : Located s [] s
  | down {s : Node} {i : Nat} {t : Node} {p : List Nat} {y : Node} : Index s i t → Located t p y → Located s (i::p) y

theorem Located.unique (a : Located s p y) (b : Located s p z) : y = z := by
  induction a with
  | here => cases b; rfl
  | down e _ ih =>
    cases b with
    | down f l =>
      cases e.unique f
      exact ih l

theorem Located.add (a : Located s p y) (e : Index y i z) :
    Located s (p++[i]) z := by
  induction a with
  | here => exact .down e .here
  | down f _ ih => exact .down f (ih e)

theorem minNat (P : Nat → Prop) (w : ∃ i, P i) : ∃ i, P i ∧ ∀ j, P j → ¬ j < i := by
  obtain ⟨i,b⟩ := w
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases e : ∃ j, j < i ∧ P j
    · obtain ⟨j,t,p⟩ := e
      exact ih j t p
    · exact ⟨i,b,fun j a t => e ⟨j,t,a⟩⟩

theorem least (g : Good s) (P : List Nat → Prop)
    (has : ∃ p y, Located s p y ∧ P p) :
    ∃ p y, Located s p y ∧ P p ∧ ∀ q z, Located s q z → P q → ¬ Before q p := by
  induction g generalizing P with
  | intro s _ ih =>
    let hit := fun i => ∃ q z, Located s (i::q) z ∧ P (i::q)
    by_cases h : ∃ i, hit i
    · obtain ⟨i,⟨v,z,d,a⟩,l⟩ := minNat hit h
      cases d with
      | @down _ _ t _ _ e c =>
        obtain ⟨p,y,b,u,m⟩ := ih t e.child (fun p => P (i::p)) ⟨v,z,c,a⟩
        refine ⟨i::p,y,.down e b,u,?_⟩
        intro q z g w r
        cases g with
        | here => contradiction
        | @down _ j v q _ f k =>
          rcases r with r|⟨rfl,r⟩
          · exact l j ⟨q,z,.down f k,w⟩ r
          · cases e.unique f
            exact m _ _ k w r
    · obtain ⟨p,y,b,u⟩ := has
      cases p with
      | cons i p => exact False.elim (h ⟨i,p,y,b,u⟩)
      | nil =>
        refine ⟨[],s,.here,u,?_⟩
        intro q z g w r
        cases q with
        | nil => contradiction
        | cons j q => exact h ⟨j,q,z,g,w⟩


abbrev Point (s : Node) := {p : List Nat // ∃ y, Located s p y}
def pre {s : Node} (p q : Point s) := Before p.val q.val
def root (h : Nat) : Node := ⟨h,[]⟩

theorem least_point (g : Good s) (Q : Point s → Prop) (has : ∃ p, Q p) :
    ∃ p, Q p ∧ ∀ q, Q q → ¬ pre q p := by
  let P := fun p => ∃ h : ∃ y, Located s p y, Q ⟨p,h⟩
  obtain ⟨⟨p,y,d⟩,u⟩ := has
  obtain ⟨z,w,e,⟨_,b⟩,t⟩ := least g P ⟨p,y,d,⟨y,d⟩,u⟩
  refine ⟨⟨z,w,e⟩,b,?_⟩
  rintro ⟨v,a,k⟩ r
  exact t v a k ⟨⟨a,k⟩,r⟩

theorem wf_of_least {α : Type} {r : α → α → Prop}
    (f : ∀ P : α → Prop, (∃ x, P x) → ∃ x, P x ∧ ∀ y, P y → ¬ r y x) :
    WellFounded r := by
  constructor
  intro x
  apply Classical.byContradiction
  intro a
  obtain ⟨v,h,b⟩ := f (fun y => ¬ Acc r y) ⟨x,a⟩
  exact h (.intro v (fun z e => Classical.byContradiction fun k => b z k e))

theorem wellFounded (s : Node) (g : Good s) : WellFounded (@pre s) :=
  wf_of_least (least_point g)

theorem zeroIndex (n) : Index (root (n+1)) 0 (root n) := ⟨1,rfl⟩

def raisePoint {n} (p : Point (root n)) : Point (root (n+1)) :=
  ⟨0::p.val,by obtain ⟨y,b⟩ := p.property; exact ⟨y,.down (zeroIndex n) b⟩⟩

theorem raise_pre (p q : Point (root n)) : pre (raisePoint p) (raisePoint q) ↔ pre p q := by
  simp [pre,raisePoint,Before]

theorem initial (p : Point (root n)) (q : Point (root (n+1)))
    (h : pre q (raisePoint p)) : ∃ v, q = raisePoint v := by
  rcases q with ⟨l,y,b⟩
  cases b with
  | here => contradiction
  | @down _ i t l _ e c =>
    have h0 : i = 0 := by
      change i < 0 ∨ i = 0 ∧ _ at h
      exact h.resolve_left (Nat.not_lt_zero _) |>.1
    subst i
    cases e.unique (zeroIndex n)
    exact ⟨⟨l,y,c⟩,rfl⟩

theorem next_root (p : Point (root n)) :
    pre (raisePoint p) ⟨[],_,Located.here⟩ := trivial

/-- A valid child has an index in some finite list. When growth is
possible, these lists strictly increase, without reordering any prefix. -/
theorem cofinal (s : Node) (i : Nat) (h : 0 < s.ht) : ∃ y, Index s i y := by
  rcases s with ⟨(_|k),A⟩
  · cases h
  · have b : i < (kids ⟨k+1,A⟩ (i+1)).length := by simp [kids,shoots];omega
    exact ⟨_,i+1,List.getElem?_eq_getElem b⟩

theorem growCut (k A n) : kids ⟨k+1,A⟩ (n+1) = kids ⟨k+1,A⟩ n ++ [dropTo k A n] := by
  rw [kids,kids,shoots_succ,List.append_assoc]

end
end BBZ.Paths
