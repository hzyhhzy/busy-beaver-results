import Cuts

/-! Exponential budgets for numerical introductions. Number induction below
takes only two units of height, regardless of the induction argument. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

variable {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

theorem num_good (he : Wf W e) (x : VN g) : nums e x ≤ W.x := he x

def price : Cap g → Nat
  | .zero | .var _ => 0
  | .more a | .exp a => price a + 1
  | .join a b => price a + price b

theorem pay (b : Cap g) (he : Wf W e) (h : price b + 2 ≤ W.h) :
    ∃ Y : World q c, Incl W Y ∧ W.h ≤ Y.h + price b ∧ b.val (nums e) ≤ Y.x := by
  induction b generalizing W with
  | zero => exact ⟨W, .refl _,Nat.le_refl _, Nat.zero_le _⟩
  | var x => exact ⟨W, .refl _,Nat.le_refl _,num_good he x⟩
  | more a ih =>
    rw [price] at h ⊢
    obtain ⟨V,l,m,i⟩ := ih he (by omega)
    obtain ⟨Y,p,q,r⟩ := V.raise (by omega)
    exact ⟨Y,l.trans p,by omega,
      Nat.le_trans (Nat.succ_le_succ i) (Nat.le_trans Nat.lt_two_pow_self r)⟩
  | exp a ih =>
    rw [price] at h ⊢
    obtain ⟨V,l,m,i⟩ := ih he (by omega)
    obtain ⟨Y,p,q,r⟩ := V.raise (by omega)
    exact ⟨Y,l.trans p,by omega,
      Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) i) r⟩
  | join a b ia ib =>
    rw [price] at h ⊢
    obtain ⟨V,l,m,i⟩ := ia he (by omega)
    obtain ⟨Y,p,q,r⟩ := ib (he.incl l) (by omega)
    exact ⟨Y,l.trans p,by omega,Nat.max_le.mpr ⟨Nat.le_trans i p.le,r⟩⟩

abbrev en (e : Env q c g) (i : Nat) := push e (k:=n) i

theorem num_assign (e : Env q c g) (i : Nat) :
    nums (en e i) = assign (nums e) i := by
  funext v; cases v <;> rfl

theorem Refutes.number (r : Cap g) (a : Numeric (n::g)) (total : Total r a)
    (p : Refutes (Form.ar a::more n Γ)) : Refutes Γ := by
  obtain ⟨m,p⟩ := p
  refine ⟨m+price r+2,?_⟩
  intro q c W e hc hh hx he t
  obtain ⟨i,le,v⟩ := total (nums e)
  obtain ⟨Y,y,h,out⟩ := pay r he (by omega)
  have ng : GoodName Y n i := Nat.le_trans le out
  have sa : Sat (.ar a) Y (en e i) := by
    rw [Sat,num_assign]
    exact v
  have l := y.le
  exact p Y _ (by omega) (by omega) (by omega) ((he.incl y).push ng)
    (((t.incl y).push _).add sa)

theorem Refutes.zero (p : Refutes (zeroF .z::more n Γ)) : Refutes Γ :=
  number .zero _ (fun _ => ⟨0,Nat.le_refl _,rfl⟩) p
theorem Refutes.succ (x : VN g) (p : Refutes (succF (.s x) .z::more n Γ)) :
    Refutes Γ :=
  number (.more (.var x)) _ (fun v => ⟨v x+1,Nat.le_refl _,rfl⟩) p
theorem Refutes.pred (x : VN g) (p : Refutes (predF x::more n Γ)) : Refutes Γ :=
  number (.var x) _ (fun v => ⟨v x-1,Nat.sub_le _ _,rfl⟩) p


theorem sat_atV_neg (D : Form (k::g)) (v : V g k) :
    Sat (D.atV v).neg W e ↔ Sat D.neg W (push e (e v)) := by
  change Sat (D.neg.atV v) W e ↔ _
  exact sat_atV _ _

/-- Realize a finite chain of negative instances along *siblings*. -/
theorem batch_induction (D : Form (n::g)) (i : Nat) (lt : i < W.x)
    (he : Wf W e) (mc : rank D < c) (lc : high (n::g) < c)
    (hk : W.h = h+1) (start : Sat D.neg W (en e i))
    (step : ∀ (Z : World q c) (j : Nat), Incl W Z → Z.h = h → j < i →
      Sat D Z (en e j) → Sat D.neg Z (en e (j+1)) → False) :
    ∃ Y : World q c, Incl W Y ∧ Y.h = h ∧ Sat D.neg Y (en e 0) := by
  have run (m : Nat) (bound : m ≤ i) :
      ∃ Y : World q c, Incl W Y ∧ Y.h = h ∧ Y.A = grow h W.A m ∧ Y.x = W.x ∧ Y.cut = W.cut ∧
        Sat D.neg Y (en e (i-m)) := by
    induction m with
    | zero =>
      obtain ⟨Y,a,b,d,y,q⟩ := W.down hk (j:=0) (by omega)
      exact ⟨Y,a,b,d,y,q,start.incl a⟩
    | succ m ih =>
      obtain ⟨Y,a,b,d,y,u,s⟩ := ih (by omega)
      obtain ⟨T,t,z,r,j,v⟩ := W.down hk (j:=m+1) (by omega)
      refine ⟨T,t,z,r,j,v,?_⟩
      have sv : Saved Y T h := Saved.of_put (.eq (v.trans u.symm)) (by omega) (by rw [r,grow,d])
      let l := i-(m+1)
      have ll : l < i := by dsimp [l];omega
      have hv : GoodName Y n l := show l ≤ Y.x from by omega
      apply sv.neg mc lc ((he.incl a).push hv)
      intro Z eZ inc pos
      apply step Z l (a.trans inc) eZ ll pos
      have eq : l+1 = i-m := by dsimp [l];omega
      rw [eq]
      exact s.incl inc
  obtain ⟨Y,a,b,_,_,_,t⟩ := run i (Nat.le_refl _)
  rw [Nat.sub_self] at t
  exact ⟨Y,a,b,t⟩

theorem Refutes.ind (D : Form (n::g)) (x : VN g) (init : (D.atV x).neg ∈ Γ)
    (base : Refutes (zeroF .z::D.neg::more n Γ))
    (step : Refutes (succF (.s .z) .z::D.up n::(D.ren (keepArg n n)).neg::
      more n (more n Γ))) : Refutes Γ := by
  obtain ⟨a,base⟩ := base
  obtain ⟨b,step⟩ := step
  refine ⟨a+b+rank D+high (n::g)+3,?_⟩
  intro q c W e hc hh hx he t
  let i := nums e x
  have eq : Sat D.neg W (en e i) := (sat_atV_neg D x).mp (t _ init)
  have le : i ≤ W.x := num_good he x
  obtain ⟨U,p,k,u⟩ := W.raise (by omega)
  have lt : i < U.x := Nat.lt_of_le_of_lt le (Nat.lt_of_lt_of_le Nat.lt_two_pow_self u)
  have pu := p.le
  obtain ⟨h,hk⟩ : ∃ h, U.h = h+1 := ⟨U.h-1,by omega⟩
  have step' (Z : World q c) (j : Nat) (inc : Incl U Z) (hl : Z.h = h) (jl : j < i)
      (pos : Sat D Z (en e j)) (neg : Sat D.neg Z (en e (j+1))) :
      False := by
    have ys := p.trans inc
    have wz := ys.le
    have j1 : GoodName Z n j := show j ≤ Z.x from by omega
    have j2 : GoodName Z n (Nat.succ j) := show j+1 ≤ Z.x from by omega
    have env := ((he.incl ys).push j1).push j2
    apply step Z _ (by omega) (by omega) (by omega) env
    apply TrueAll.add
    · apply TrueAll.add
      · apply TrueAll.add (((t.incl ys).push _).push _)
        exact (sat_keep D.neg _ _).mpr neg
      · exact (sat_up D _).mpr pos
    · rfl
  obtain ⟨Y,y,d,s⟩ := batch_induction D i lt (he.incl p) (by omega) (by omega) hk
    (eq.incl p) step'
  have ys := p.trans y
  have wy := ys.le
  have z : GoodName Y n (0 : Nat) := Nat.zero_le _
  apply base Y _ (by omega) (by omega) (by omega) ((he.incl ys).push z)
  exact (((t.incl ys).push _).add s).add rfl

end
end BBZ
