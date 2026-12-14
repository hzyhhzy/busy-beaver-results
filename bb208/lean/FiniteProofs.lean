import Witness

/-! A version for the explicitly presented recursive calculus ZOmega.
Inputs, outputs and certificates are numbers. The matrix is a bounded
arithmetic formula. Its only atomic tests compare terms. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

inductive Check : Ctx → Type where
  | ar {g : Ctx} (a : ZOmega.Test g) : Check g
  | neg {g : Ctx} (a : Check g) : Check g
  | conj {g : Ctx} (a b : Check g) : Check g
  | someLt {g : Ctx} (x : VN g) (a : Check (n::g)) : Check g

def Check.form : {g : Ctx} → Check g → ZOmega.Form g
  | _, .ar a => .ar a
  | _, .neg a => .neg a.form
  | _, .conj a b => .conj a.form b.form
  | _, .someLt x a => .ex n (.conj (.ar (.lt (.v .z) (.v (.s x)))) a.form)

def Check.val : {g : Ctx} → Check g → Numeric g
  | _, .ar a,e => a.val e
  | _, .neg a,e => ¬a.val e
  | _, .conj a b,e => a.val e ∧ b.val e
  | _, .someLt x a,e => ∃ j < e x, a.val (assign e j)

def raw (a : Check g) := tr (ZOmega.compile a.form)

@[simp] theorem nums_act (e : Env q c g) (f) : nums (act f e) = nums e := rfl
theorem check_exact (a : Check g) {e : Env q c g} (v : Wf W e) :
    Sat (raw a) W e ↔ a.val (nums e) := by
  induction a generalizing W with
  | ar a => rfl
  | neg a ih =>
    change Sat (raw a).neg W e ↔ ¬a.val (nums e)
    constructor
    · exact fun h b => h.conflict ((ih v).mpr b)
    · intro h Y f m s
      exact h ((ih (v.carry m)).mp s)
  | conj a b i j =>
    exact and_congr (i v) (j v)
  | someLt x a ih =>
    constructor
    · rintro ⟨j,b,l,h⟩
      refine ⟨j,l,?_⟩
      exact (congrArg a.val (num_assign e j)).mp ((ih (v.push b)).mp h)
    · rintro ⟨j,l,r⟩
      have t : GoodName W n j := Nat.le_trans (Nat.le_of_lt l) (num_good v x)
      rw [←num_assign] at r
      exact ⟨j,t,l,(ih (v.push t)).mpr r⟩

/-- The three variables (in de Bruijn order) are the finite verification
certificate, the numerical answer, and the numerical input. -/
def claim (a : Check [n,n,n]) : ZOmega.Form [] :=
  .all n (.ex n (.ex n a.form))

def ar3 (i j w : Nat) := assign (assign (assign (g:=[]) (fun x => nomatch x) i) j) w
def Output (a : Check [n,n,n]) (i j : Nat) := ∃ w, a.val (ar3 i j w)

theorem bounded_outputs {a : Check [n,n,n]} (p : ZOmega.Proves (claim a)) :
    ∃ N, ∀ i ≥ N, ∃ j < B i, ∃ w < B i, a.val (ar3 i j w) := by
  have u : Close [(Form.all n (.ex n (.ex n (raw a)))).neg] :=
    erase (ZOmega.includeProof p)
  obtain ⟨N,t⟩ := single u
  refine ⟨N,?_⟩
  intro i hi
  obtain ⟨c,W,y,hlt,hy,r⟩ := t i hi
  obtain ⟨w,hw,sa⟩ := r
  have ii : GoodName W n i := hlt
  have va := ((nil_wf W).push ii).push (show GoodName W n y from hy)
  have res := (check_exact a (va.push hw)).mp sa
  refine ⟨y, Nat.lt_of_le_of_lt hy W.less, w, Nat.lt_of_le_of_lt hw W.less, ?_⟩
  change a.val (nums (en (en (en (nilEnv (.count (B i)) c) i) y) w)) at res
  have eq : nums (nilEnv (.count (B i)) c) = (fun x : VN [] => nomatch x) := by funext x; cases x
  change Nat at w
  rw [num_assign,num_assign,num_assign,eq] at res
  exact res


/-- The check and the proof in this definition have finite syntax. An
output is accepted just when some numerical history passes the check. -/
def ProvablyTotal (f : Nat → Nat) : Prop :=
  ∃ a : Check [n,n,n], ZOmega.Proves (claim a) ∧
    ∀ i j, Output a i j ↔ j = f i

theorem finite_domination (t : ProvablyTotal f) : Dominated f := by
  obtain ⟨a,d,graph⟩ := t
  obtain ⟨N,u⟩ := bounded_outputs d
  refine ⟨N,?_⟩
  intro i hi
  obtain ⟨j,b,w,_,p⟩ := u i hi
  exact ((graph i j).mp ⟨w,p⟩) ▸ b

/-- In particular there is no totality proof in this presentation for
a numerical representation of the counter itself. -/
theorem no_uniform_proof : ¬ ProvablyTotal B := by
  intro t
  obtain ⟨N,h⟩ := finite_domination t
  exact Nat.lt_irrefl _ (h N (Nat.le_refl N))


end
end BBZ
