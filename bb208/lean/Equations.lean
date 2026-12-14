import Segments

/-! Verification of the hierarchy equations as equations on a single
    well-order. All finite approximations start at zero and stop after
    their last point. A nonconstant approximation is strictly increasing
    and its union is the specified initial segment. -/
set_option autoImplicit false
namespace BBZ.Paths
open Fast
noncomputable section

variable {s y z : Node} {i j k n m : Nat} {p q v : List Nat}

def grows {α : Type} (P : Nat → α → Prop) :=
  ∀ n, (∀ a, P n a → P (n+1) a) ∧ ∃ a, ¬ P n a ∧ P (n+1) a

/-- Constant approximations give zero and successor cuts.
    At a limit, the nth cut uses the nth input. -/
def Evaluates {α : Type} (r : α → α → Prop) (F : α → NFun)
    (S : α → Prop) (g : NFun) : Prop :=
  ∃ P : Nat → α → Prop,
    (∀ q, S q ↔ ∃ n, P n q) ∧
    ((∀ n, P n = P 0) ∨ grows P) ∧
    ∀ n, ∃ f, covers r F (P n) f ∧ g n = f n

def prior (s : Node) (p : List Nat) (n : Nat) :=
  let t := read s Nat.succ p
  fold (kids t.1 n) t.2 n

theorem local_value (a : Point s) : Evaluates pre (endAt s)
    (fun q => pre q a) (prior s a.val) := by
  obtain ⟨y,d⟩ := a.property
  refine ⟨fun n => cut s a.val (kids y n).length,?_,?_,?_⟩
  · intro q
    obtain ⟨_,b⟩ := q.property
    exact left_union d b
  · rcases y with ⟨(_|k),A⟩
    · exact .inl fun _ => rfl
    · right
      intro n
      dsimp only
      rw [growCut,List.length_append,List.length_singleton]
      refine ⟨fun _ h => left_mono (Nat.le_succ _) h,?_⟩
      let j := (kids ⟨k+1,A⟩ n).length
      obtain ⟨t,b⟩ := cofinal ⟨k+1,A⟩ j (Nat.succ_pos _)
      refine ⟨⟨_,_,d.add b⟩,?_,?_⟩
      · exact fun l => Nat.lt_irrefl j ((left_slot a.val j j).mp l)
      · exact (left_slot _ _ _).mpr (Nat.lt_succ_self j)
  intro n
  refine ⟨_,finite_piece d n,?_⟩
  simp only [prior,read_node d]

theorem Located.good (d : Located s p y) (a : Good s) : Good y := by
  induction d with
  | here => exact a
  | down e _ ih => exact ih (a.inv e.child)

theorem local_successor (a : Point s) (h : Good s) (n) :
    endAt s a n = iter (prior s a.val) n n := by
  obtain ⟨y,d⟩ := a.property
  have ok : Good (read s Nat.succ a.val).1 := (read_node d _).symm ▸ d.good h
  exact transform_eq ok _ _

def after (a : Place) := afterPath (root a.height) a.path
def atPoint (a : Place) := prior (root a.height) a.path

theorem read_norm (n p) :
    read (root (norm n p).1) Nat.succ (norm n p).2 = read (root n) Nat.succ p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    cases p with
    | nil => rfl
    | cons i p =>
      cases i with
      | zero => exact ih p
      | succ _ => rfl

theorem after_include (p : Point (root n)) :
    after (includeAt p) = endAt (root n) p := by
  change afterPath (root (norm n p.val).1) (norm n p.val).2 = afterPath (root n) p.val
  simp only [afterPath,read_norm]

theorem earlier_place (b : Place) (p : Point (root n)) (e : lt b (includeAt p)) :
    ∃ q : Point (root n), includeAt q = b := by
  apply (include_range b n).mpr
  have h : (includeAt p).height ≤ n := norm_height _ _
  rcases e with l|⟨l,_⟩
  · exact Nat.le_trans (Nat.le_of_lt l) h
  · exact Nat.le_trans (Nat.le_of_eq l) h

def liftCut (P : Point (root n) → Prop) (b : Place) := ∃ q, includeAt q = b ∧ P q

theorem lift_iff (P : Point (root n) → Prop) (q) :
    liftCut P (includeAt q) ↔ P q := by
  constructor
  · rintro ⟨v,t,k⟩
    exact include_inj _ _ t ▸ k
  exact fun k => ⟨_,rfl,k⟩

theorem lift_covers {P : Point (root n) → Prop} {g : NFun}
    (h : covers pre (endAt _) P g) : covers lt after (liftCut P) g := by
  rcases h with ⟨rfl,h⟩|⟨b,rfl,h⟩
  · left
    refine ⟨rfl,?_⟩
    rintro _ ⟨q,_,d⟩
    exact h q d
  right
  refine ⟨includeAt b,(after_include _).symm,?_⟩
  intro q
  constructor
  · rintro ⟨v,rfl,k⟩
    rcases (h v).mp k with l|rfl
    · exact .inl ((include_pre _ _).mpr l)
    · exact .inr rfl
  rintro (l|rfl)
  · obtain ⟨v,rfl⟩ := earlier_place _ _ l
    exact (lift_iff _ _).mpr ((h _).mpr (.inl ((include_pre _ _).mp l)))
  · exact (lift_iff _ _).mpr ((h _).mpr (.inr rfl))

theorem lift_value (p : Point (root n)) :
    Evaluates lt after (fun b => lt b (includeAt p)) (prior (root n) p.val) := by
  obtain ⟨P,c,g,d⟩ := local_value p
  refine ⟨fun i => liftCut (P i),?_,?_,?_⟩
  · intro b
    constructor
    · intro l
      obtain ⟨v,rfl⟩ := earlier_place _ _ l
      obtain ⟨k,t⟩ := (c v).mp ((include_pre _ _).mp l)
      exact ⟨k,(lift_iff _ _).mpr t⟩
    · rintro ⟨k,v,rfl,w⟩
      exact (include_pre _ _).mpr ((c v).mpr ⟨k,w⟩)
  · rcases g with t|t
    · exact .inl fun k => congrArg liftCut (t k)
    right
    intro k
    obtain ⟨l,v,h,b⟩ := t k
    constructor
    · rintro x ⟨q,rfl,w⟩
      exact ⟨q,rfl,l _ w⟩
    · exact ⟨includeAt v,fun w => h ((lift_iff _ _).mp w),(lift_iff _ _).mpr b⟩
  intro k
  obtain ⟨f,h,l⟩ := d k
  exact ⟨f,lift_covers h,l⟩


theorem at_equation (a : Place) :
    Evaluates lt after (fun b => lt b a) (atPoint a) := by
  obtain ⟨p,t⟩ := (include_range a a.height).mpr (Nat.le_refl _)
  have eq : atPoint (includeAt p) = prior (root a.height) p.val := by
    funext k
    change prior (root (norm a.height p.val).1) (norm a.height p.val).2 k = _
    simp only [prior,read_norm]
  have h := lift_value p
  rw [← eq,t] at h
  exact h

theorem successor (a : Place) (n : Nat) :
    after a n = iter (atPoint a) n n :=
  local_successor (s:=root a.height) ⟨a.path,a.valid⟩ (root_good _) n

theorem limit_equation : Evaluates lt after (fun _ => True) limitFunction := by
  refine ⟨fun k a => a.height ≤ k,?_,.inr ?_,?_⟩
  · intro a
    exact iff_of_true trivial ⟨a.height,Nat.le_refl _⟩
  · intro k
    exact ⟨fun _ l => Nat.le_succ_of_le l,top (k+1),Nat.not_succ_le_self k,Nat.le_refl _⟩
  intro k
  exact ⟨after (top k),.inr ⟨top k,rfl,fun a => (top_height a k).symm⟩,rfl⟩

/-- Zero, successor, and limit equations on the well-ordered union.
    The nth top-level approximation ends at the root of height n. -/
theorem hierarchy :
    WellFounded lt ∧
    (∀ a b, lt a b ∨ a = b ∨ lt b a) ∧
    (∀ a b c, lt a b → lt b c → lt a c) ∧
    (∀ a, Evaluates lt after (fun b => lt b a) (atPoint a)) ∧
    (∀ a n, after a n = iter (atPoint a) n n) ∧
    Evaluates lt after (fun _ => True) limitFunction ∧
    (∀ n, limitFunction n = after (top n) n) ∧
    (∀ n, successorFunction n = iter limitFunction n n) :=
  ⟨union_wf,total,fun _ _ _ u v => Before.trans u v,at_equation,successor,
    limit_equation,fun _ => rfl,fun _ => rfl⟩

end
end BBZ.Paths
