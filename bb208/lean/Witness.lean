import Collect
import Calculus

/-! The small-witness theorem for extensional finite-order arithmetic,
including the universal numerical diagram. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

variable {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

theorem close_refutes (p : Close Γ) : Refutes Γ := by
  induction p with
  | clash _ i j => exact .clash i j
  | cut _ _ _ a b => exact a.cut b
  | thin i _ a => exact a.thin i
  | dn m _ a => exact .dn m a
  | pair m _ a => exact .pair m a
  | branch m _ _ a b => exact .branch m a b
  | fresh m _ a => exact .fresh m a
  | useAt x m _ a => exact .useAt x m a
  | nonempty k _ a => exact .nonempty k a
  | arithmetic t => exact .arithmetic t
  | number b a t _ d => exact .number b a t d
  | replace _ _ _ m l _ a => exact .replace m l a
  | zero _ d => exact .zero d
  | succ x _ d => exact .succ x d
  | pred x _ d => exact .pred x d
  | induction a x i _ _ u v => exact .ind a x i u v
  | collect a _ d => exact .collect a d

def nilEnv (q : Budget) (c : Nat) : Env q c [] := fun _ v => nomatch v
theorem nil_wf (W : World q c) : Wf W (nilEnv q c) := by intro _ v; cases v

/-- No formula restriction on the proofs. At this stage the conclusion
still uses the forcing interpretation for the matrix. -/
theorem single {M : Form [n,n]}
    (d : Close [(.neg (Form.all n (.ex n M)))]) :
    ∃ N, ∀ i ≥ N, ∃ (c : Nat) (U : World (.count (B i)) c) (w : Nat),
      i ≤ U.x ∧ w ≤ U.x ∧ Sat M U (en (en (nilEnv _ _) i) w) := by
  obtain ⟨m,p⟩ := close_refutes d
  refine ⟨m+2,?_⟩
  intro i hi
  obtain ⟨W,h,nx⟩ := initial i m hi
  apply Classical.byContradiction
  intro no
  let e := nilEnv (.count (B i)) m
  have a : Sat (.neg (.ex n M)) W (en e i) := by
    intro U f ext t
    have same : act f (en e i) = en e i := by
      funext _ v
      cases v with
      | z => rfl
      | s j => cases j
    rw [same] at t
    obtain ⟨w,b,r⟩ := t
    exact no ⟨m,U,w,Nat.le_trans nx ext.le,b,r⟩
  have x : Sat (.ex n (.neg (.ex n M))) W e := ⟨i,nx,a⟩
  have nx0 : Sat (.neg (.neg (.ex n (.neg (.ex n M))))) W e := by
    intro U f ex u
    exact u.conflict (x.sub (ex.weaken (by rw [rank];omega)))
  apply p W e (Nat.le_refl _) h (by omega) (nil_wf W)
  exact (TrueAll.add (Γ:=[]) (by intro a t; cases t) nx0)

theorem small_witness {R : Nat → Nat → Prop} (d : Derivable (bound R)) :
    ∃ N, ∀ i ≥ N, ∃ w < B i, R i w := by
  obtain ⟨N,u⟩ := single (M:=.ar (fun v => R (v (.s .z)) (v .z))) (lower d)
  refine ⟨N,?_⟩
  intro i hi
  obtain ⟨_,U,w,_,b,t⟩ := u i hi
  exact ⟨w,Nat.lt_of_le_of_lt b U.less,t⟩

def Dominated (f : Nat → Nat) : Prop := ∃ N, ∀ i ≥ N, f i < B i

/-- This includes trace checks where the output is part of a trace code.
The proof is allowed to use arbitrary higher-type intermediate results. -/
theorem dominates {R : Nat → Nat → Prop} (d : Derivable (bound R))
    (correct : ∀ i w, R i w → f i ≤ w) : Dominated f := by
  obtain ⟨N,t⟩ := small_witness d
  refine ⟨N,?_⟩
  intro i hi
  obtain ⟨w,l,r⟩ := t i hi
  exact Nat.lt_of_le_of_lt (correct _ _ r) l

end
end BBZ
