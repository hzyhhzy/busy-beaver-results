import UnionOrder

/-! A cut passes through a node's first k children, including all
    completed subtrees to its left. At k = 0 it is the incoming cut.
    Every such finite stop is empty or has a last path. -/
set_option autoImplicit false
namespace BBZ.Paths
open Fast
noncomputable section

variable {s y z : Node} {i j k n m : Nat} {p q v : List Nat}

/-- Paths strictly to the left of the indicated child slot. -/
def left : List Nat → Nat → List Nat → Prop
  | _, _, [] => False
  | [], k, j::_ => j < k
  | i::p, k, j::q => j < i ∨ j = i ∧ left p k q

theorem left_child (p q : List Nat) (i : Nat) :
    left (p++[i]) 0 q ↔ left p i q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => exact Iff.rfl
    | cons j q => cases q <;> simp [left]
  | cons j p ih =>
    cases q <;> simp [left,ih]

theorem left_root (q : List Nat) : ¬ left [] 0 q := by cases q <;> simp [left]

theorem left_succ (p q : List Nat) (k) :
    left p (k+1) q ↔ Before q (p++[k]) ∨ q = p++[k] := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => simp [left,Before]
    | cons i q =>
      cases q <;> simp [left,Before] <;> omega
  | cons i p ih =>
    cases q with
    | nil => simp [left,Before]
    | cons j q =>
      simp only [List.cons_append,left,Before,ih,List.cons.injEq]
      rw [and_or_left, or_assoc]

theorem left_mono (e : i ≤ j) (a : left p i q) : left p j q := by
  induction p generalizing q with
  | nil =>
    cases q with
    | nil => contradiction
    | cons _ _ => exact Nat.lt_of_lt_of_le a e
  | cons _ _ ih =>
    cases q with
    | nil => contradiction
    | cons _ _ => exact Or.imp id (fun b => ⟨b.1,ih b.2⟩) a

theorem left_slot (p : List Nat) (i j) : left p i (p++[j]) ↔ j < i := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp [left,ih]

theorem left_union (d : Located s p y) (t : Located s q z) :
    Before q p ↔ ∃ n, left p (kids y n).length q := by
  induction d generalizing q z with
  | here =>
    cases t with
    | here => simp [Before,left]
    | @down _ j _ _ _ e _ =>
      obtain ⟨n,a⟩ := e
      exact iff_of_true trivial ⟨n,(List.getElem?_eq_some_iff.mp a).choose⟩
  | @down _ i u p _ e _ ih =>
    cases t with
    | here => simp [Before,left]
    | @down _ j v q _ a b =>
      by_cases he : j = i
      · subst j; cases e.unique a
        simpa [Before,left] using ih b
      · simp [Before,left,he]

theorem kids_prefix (s : Node) (l : m ≤ n) :
    ∃ u, kids s n = kids s m ++ u := by
  obtain ⟨u,e⟩ := shoots_add s l
  exact ⟨u,by rw [kids,kids,e,List.append_assoc]⟩

theorem enough (b : i < (kids s n).length) : i < (kids s (i+1)).length := by
  rcases s with ⟨(_|k),A⟩
  · exact b
  · simp [kids,shoots];omega

theorem read_same (a : i < (kids s m).length) (b : i < (kids s n).length) :
    (kids s m)[i]? = (kids s n)[i]? ∧
      (kids s m).take i = (kids s n).take i := by
  have step {m n} (a : i < (kids s m).length) (l : m ≤ n) :
      (kids s m)[i]? = (kids s n)[i]? ∧
      (kids s m).take i = (kids s n).take i := by
    obtain ⟨u,e⟩ := kids_prefix s l
    rw [e,List.getElem?_append_left a,List.take_append_of_le_length (Nat.le_of_lt a)]
    exact ⟨rfl,rfl⟩
  rcases Nat.le_total m n with l|l
  · exact step a l
  · have h := step b l
    exact ⟨h.1.symm,h.2.symm⟩

/-- The second component is the function at the incoming cut. -/
def read (s : Node) (g : NFun) : List Nat → Node × NFun
  | [] => (s,g)
  | i::p =>
    let L := kids s (i+1)
    read (L[i]?.getD s) (fold (L.take i) g) p

theorem read_append (s g p q) :
    read s g (p++q) = read (read s g p).1 (read s g p).2 q := by
  induction p generalizing s g with
  | nil => rfl
  | cons i p ih => exact ih _ _

theorem read_one (g : NFun) (a : i < (kids s m).length) :
    read s g [i] = ((kids s m)[i], fold ((kids s m).take i) g) := by
  obtain ⟨r,t⟩ := read_same (enough a) a
  simp [read,r,t,a]

theorem read_node (d : Located s p y) (g) : (read s g p).1 = y := by
  induction d generalizing g with
  | here => rfl
  | @down s i z p _ e _ ih =>
    obtain ⟨m,b⟩ := e
    obtain ⟨u,eq⟩ := List.getElem?_eq_some_iff.mp b
    rw [show i::p = [i]++p from rfl,read_append,read_one _ u]
    simp only [eq];exact ih _


def afterPath (s : Node) (p : List Nat) :=
  transform (read s Nat.succ p).1 (read s Nat.succ p).2

def endAt (s : Node) (p : Point s) := afterPath s p.val

def covers {α : Type} (r : α → α → Prop) (F : α → NFun) (P : α → Prop) (g : NFun) :=
  (g = Nat.succ ∧ ∀ q, ¬ P q) ∨
  ∃ b, g = F b ∧ ∀ q, P q ↔ r q b ∨ q = b

def cut (s : Node) (p : List Nat) (i : Nat) (q : Point s) := left p i q.val

theorem append_slot (a : i < (kids y m).length) (d : Located s p y) :
    ∃ f, Located s (p++[i]) f ∧
      read s Nat.succ (p++[i]) =
        (f, fold ((kids y m).take i) (read s Nat.succ p).2) := by
  refine ⟨_,d.add ⟨m,List.getElem?_eq_getElem a⟩,?_⟩
  rw [read_append,read_node d,read_one _ a]

theorem positive_cut (a : i < (kids y m).length) (d : Located s p y) :
    covers pre (endAt s) (cut s p (i+1)) (fold ((kids y m).take (i+1)) (read s Nat.succ p).2) := by
  obtain ⟨f,e,h⟩ := append_slot a d
  refine .inr ⟨⟨_,_,e⟩,?_,?_⟩
  · change _ = afterPath s (p++[i])
    rw [afterPath,h,List.take_add_one,List.getElem?_eq_getElem a,fold_append]
    have fe := (d.add (z:=(kids y m)[i]) ⟨m,List.getElem?_eq_getElem a⟩).unique e
    simp only [fe];rfl
  intro q
  exact (left_succ p q.val i).trans (or_congr_right ⟨fun t => Subtype.ext t,fun t => congrArg Subtype.val t⟩)

theorem rear {P : List Nat → Prop} (nil : P []) (last : ∀ v i, P v → P (v++[i])) (v) : P v := by
  suffices h : ∀ q : List Nat, P q.reverse from by simpa using h v.reverse
  intro q
  induction q with
  | nil => exact nil
  | cons i p ih => rw [List.reverse_cons]; exact last _ _ ih

theorem incoming (d : Located s p y) :
    covers pre (endAt s) (cut s p 0) (read s Nat.succ p).2 := by
  suffices aux : ∀ (v : List Nat) (z), Located s v z →
      covers pre (endAt s) (cut s v 0) (read s Nat.succ v).2 from aux _ _ d
  intro v
  induction v using rear with
  | nil => intro z l; exact .inl ⟨rfl,fun q => left_root q.val⟩
  | last v i ih =>
    intro z l
    have split {s v i z} (l : Located s (v++[i]) z) :
        ∃ u, Located s v u ∧ Index u i z := by
      induction v generalizing s with
      | nil => cases l with | down f l => cases l; exact ⟨_,.here,f⟩
      | cons j v ih =>
        cases l with
        | down f t =>
          obtain ⟨u,b,e⟩ := ih t
          exact ⟨u,.down f b,e⟩
    obtain ⟨u,b,m,h⟩ := split l
    have a := (List.getElem?_eq_some_iff.mp h).choose
    obtain ⟨_,_,ev⟩ := append_slot a b
    rw [ev]
    have cs : cut s (v++[i]) 0 = cut s v i := by
      funext q; exact propext (left_child v q.val i)
    rw [cs]
    cases i with
    | zero => exact ih u b
    | succ k => exact positive_cut (Nat.lt_of_succ_lt a) b

theorem finite_piece (d : Located s p y) (m : Nat) :
    covers pre (endAt s) (cut s p (kids y m).length)
      (fold (kids y m) (read s Nat.succ p).2) := by
  generalize e : (kids y m).length = k
  cases k with
  | zero =>
    rw [List.eq_nil_of_length_eq_zero e]
    exact incoming d
  | succ k =>
    have t := positive_cut (i:=k) (m:=m) (by omega : k < (kids y m).length) d
    rwa [List.take_of_length_le (Nat.le_of_eq e)] at t

end
end BBZ.Paths
