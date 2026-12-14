import Prescription

/-! Return uses a membership fact at the selected native position. No recursive
    call at the return height is used in this proof. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
variable {A B : Tab} {i j : Nat} {f : Nat → Nat} {α : Val}

namespace Gate
variable (g : Gate A B f i)
include g

theorem allowed : Permitted B (glue B A (move B f i)) i (level B i) where
  legal := g.legal
  len := by simp
  same _ hj := cell_glue _ _ hj
  away j lo hi := by
    rw [glue_length] at hi
    obtain ⟨x,hx,rfl⟩ : ∃ x, x < A.length ∧ j = B.length+x :=
      ⟨j-B.length,by omega,by omega⟩
    exact g.fresh hx
  reads j lo hi y := by
    rw [glue_length] at hi
    obtain ⟨x,hx,rfl⟩ : ∃ x, x < A.length ∧ j = B.length+x :=
      ⟨j-B.length,by omega,by omega⟩
    rw [cell_copy _ _ hx]
    intro _
    simp only [shift_f,Function.comp_apply]
    rcases g.casesOf ((cell A x).f y) with ⟨h,e⟩|⟨z,h,_,e⟩|⟨_,_,e⟩
    · exact .inl (e.symm ▸ h)
    · exact .inr (.inl (by rw [e]; exact h.2))
    · exact .inr (.inr (by rw [e]; omega))

theorem assign (α : Val) : ∃ β : Val, PreAg i α β ∧
    piece (level B i) B β = piece (level B i) B (α ∘ f) ∧
    ∀ x, x < A.length → β (move B f i x) = α x := by
  let β : Val := fun j =>
    α (if j < B.length then (if j < i then j else f j) else j-B.length)
  refine ⟨β,?_,?_,?_⟩
  · intro x hx
    simp only [β,if_pos (Nat.lt_trans hx g.lt),if_pos hx]
  · funext k hk j
    unfold piece
    split
    · rename_i e
      have l : level B j ≤ level B i := Nat.le_of_lt (by rw [e.2]; exact hk)
      simp only [β,if_pos e.1,Function.comp_apply]
      by_cases a : j < i
      · rw [if_pos a,g.fixLow a l]
      · rw [if_neg a]
    · rfl
  · intro x hx
    exact congrArg α (g.back hx).2.2
end Gate

theorem Correct.back (c : Correct A α) {a : Row} (ha : a ∈ A) (ok : Passes a i) :
    Good (backTo A a i) := by
  have g := c.legal.gate ha ok.1 ok.2.1 ok.2.2
  have tr : Tr ⟨a.k,a.src⟩ (α ∘ a.f) := by
    obtain ⟨j,hj,rfl⟩ := mem_cell ha
    exact (c.pass j hj).2
  have value := tr i g.lt g.native
  change holds (α (a.f i) (level a.src i)) ⟨a.k,a.src⟩
    (piece (level a.src i) a.src (α ∘ a.f)) at value
  have lvl : level a.src i = level A i := by
    simpa only [g.fixed] using (g.maps.lvl g.lt).symm
  have pinAt : α i (level a.src i) = pin i (level a.src i) α := by
    rw [lvl]
    exact c.native i g.leftBound g.nativeOut
  rw [g.fixed,pinAt,pin,holds_make] at value
  obtain ⟨β,m,p,u⟩ := g.assign α
  apply value g.lt _ g.allowed β m p
  intro j hj h
  change a.src.length ≤ j at hj
  rw [glue_length] at h
  obtain ⟨x,hx,rfl⟩ : ∃ x, x < A.length ∧ j = a.src.length + x :=
    ⟨j-a.src.length,by omega,by omega⟩
  rw [cell_copy _ _ hx]
  have ch := c.pass x hx
  refine ⟨ch.1, ch.2.change ?_⟩
  intro z hz
  have hz' := (c.legal.fits hx).maps.into hz
  exact congrFun (u _ hz').symm _

theorem upper (h : Nat) :
    ∀ {A α}, Correct A α → Good ⟨h,A⟩ ∧ Tr ⟨h,A⟩ α := by
  induction h with
  | zero =>
    have first {A α} (c : Correct A α) : Good ⟨0,A⟩ := by
      constructor; intro s r
      cases r with | ret ha ok => exact c.back ha ok
    intro A α c
    exact ⟨first c,c.trace @first⟩
  | succ h ih =>
    have first {A α} (c : Correct A α) : Good ⟨h+1,A⟩ := by
      constructor; intro s r
      cases r with
      | ret ha ok => exact c.back ha ok
      | lower j =>
        have walk (n : Nat) : ∃ β, Correct (grow h A n) β := by
          induction n with
          | zero => exact ⟨α,c⟩
          | succ n p =>
            obtain ⟨β,b⟩ := p
            exact b.put (ih b).1 (ih b).2
        obtain ⟨β,b⟩ := walk j
        exact (ih b).1
    intro A α c
    exact ⟨first c,c.trace @first⟩

theorem root_good (h : Nat) : Good ⟨h,[]⟩ := (upper h Correct.empty).1

end
end BBZ
