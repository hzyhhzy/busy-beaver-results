import Values

/-! Set assigned to a native position. Its body speaks only of accessibility,
arbitrary assignments and checks on rows. It does not use correctness. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
variable {r i j : Nat} {A B : Tab} {α β : Val} {S : Node}

def PreAg (i : Nat) (α β : Val) : Prop := ∀ x, x < i → α x = β x

structure Permitted (P D : Tab) (i r : Nat) : Prop where
  legal : Legal D
  len : P.length ≤ D.length
  same : ∀ j, j < P.length → cell D j = cell P j
  away : ∀ j, P.length ≤ j → j < D.length → ¬Home D j
  reads : ∀ j, P.length ≤ j → j < D.length → ∀ y, y < (cell D j).src.length →
    let x := (cell D j).f y
    x < i ∨ level P x < r ∨ P.length ≤ x

def PinBody (i r : Nat) (α : Val) (T : Node) (z : Lower r) :=
  i < T.tab.length → ∀ D, Permitted T.tab D i r → ∀ β,
    PreAg i α β → piece r T.tab β = z →
    (∀ j, T.tab.length ≤ j → j < D.length → Checks (cell D j) β) →
    Good ⟨T.ht,D⟩

def pin (i r : Nat) (α : Val) : Obj r := makeObj (PinBody i r α)

theorem pin_eq (m : PreAg i α β) (r : Nat) : pin i r α = pin i r β := by
  unfold pin PinBody
  have he (γ) : PreAg i α γ = PreAg i β γ := by
    apply propext
    exact ⟨fun h x hx => (m x hx).symm.trans (h x hx),
           fun h x hx => (m x hx).trans (h x hx)⟩
  simp only [he]

structure Correct (A : Tab) (α : Val) : Prop where
  legal : Legal A
  pass : ∀ j, j < A.length → Checks (cell A j) α
  native : ∀ j, j < A.length → Home A j → α j (level A j) = pin j (level A j) α

theorem Correct.empty : Correct [] (fun _ => emptyBox) where
  legal := Legal.empty
  pass _ h := nomatch h
  native _ h := nomatch h

theorem Correct.put {k : Nat} (c : Correct A α)
    (a : Good ⟨k,A⟩) (t : Tr ⟨k,A⟩ α) : ∃ β, Correct (BBZ.put k A) β := by
  let box : Box := fun r => pin A.length r α
  let β : Val := fun j => if j = A.length then box else α j
  have same : PreAg A.length α β := by
    intro j hj; simp [β, Nat.ne_of_lt hj]
  refine ⟨β,c.legal.put k,?_,?_⟩
  · intro j hj
    rw [put_length] at hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [cell_new]
      have old : Checks (Row.mk k A id) α := ⟨a,t⟩
      exact old.congr (fun i hi => same i hi)
    · rw [cell_put _ lt]
      apply (c.pass j lt).congr
      exact fun i hi => same _ ((c.legal.fits lt).maps.into hi)
  · intro j hj hn
    rw [put_length] at hj
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hj) with rfl|lt
    · rw [←pin_eq same]
      simp only [β,if_true,box]
    · rw [Home,cell_put _ lt] at hn
      have sub : PreAg j α β := fun i hi => same _ (Nat.lt_trans hi lt)
      rw [show level (BBZ.put k A) j = level A j from congrArg Row.k (cell_put k lt),←same j lt,←pin_eq sub]
      exact c.native j lt hn

/-- After proving the accessibility implication at a height we get the
    corresponding membership statement at the very same height. -/
theorem Correct.trace {h : Nat} (c : Correct A α)
    (done : ∀ {D γ}, Correct D γ → Good ⟨h,D⟩) : Tr ⟨h,A⟩ α := by
  intro i hi orig
  change i < A.length at hi
  change Home A i at orig
  change holds (α i (level A i)) ⟨h,A⟩ (piece (level A i) A α)
  rw [c.native i hi orig,pin,holds_make]
  intro _ D extn β pre eq checks
  change Permitted A D i (level A i) at extn
  change piece (level A i) A β = piece (level A i) A α at eq
  let γ : Val := fun j => if j < A.length then α j else β j
  have old (j) (hj : j < A.length) : γ j = α j := if_pos hj
  apply done (γ:=γ)
  refine ⟨extn.legal,?_,?_⟩
  · intro j hj
    by_cases hj' : j < A.length
    · rw [extn.same j hj']
      apply (c.pass j hj').congr
      exact fun y hy => (old _ ((c.legal.fits hj').maps.into hy)).symm
    · have ge := Nat.le_of_not_lt hj'
      apply (checks j ge hj).change
      intro y hy
      let x := (cell D j).f y
      have f := (extn.legal.fits hj).maps
      change β x (level (cell D j).src y) = γ x (level (cell D j).src y)
      by_cases hx : x < A.length
      · have lv : level (cell D j).src y = level A x := by
          rw [←f.lvl hy]; exact congrArg Row.k (extn.same x hx)
        rw [lv,old x hx]
        rcases extn.reads j ge hj y hy with sm|lo|big
        · rw [pre x sm]
        · exact piece_eq eq hx lo
        · exact False.elim (Nat.not_le_of_lt hx big)
      · rw [show γ x = β x from if_neg hx]
  · intro j hj oj
    have hj' : j < A.length := by
      apply Classical.byContradiction; intro hu
      exact extn.away j (Nat.le_of_not_lt hu) hj oj
    rw [Home,extn.same j hj'] at oj
    have same : PreAg j γ α := fun y hy => old y (Nat.lt_trans hy hj')
    rw [show level D j = level A j from congrArg Row.k (extn.same j hj'),old j hj',pin_eq same]
    exact c.native j hj' oj
end
end BBZ
