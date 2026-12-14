import Meaning

/-! The bound is per proof. It depends neither on the cutoff nor on the size
of the numbers encountered when applying a proof. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

variable {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

def Refutes (Γ : Hyps g) : Prop :=
  ∃ m : Nat, ∀ ⦃q c⦄ (W : World q c) (e : Env q c g),
    m ≤ c → m ≤ W.h → m ≤ W.x → Wf W e → TrueAll Γ W e → False

theorem Saved.neg (sv : Saved W Y h) (r : rank A < c)
    (sz : high g < c) (v : Wf W e)
    (ban : ∀ Z : World q c, Z.h = h → Incl W Z → Sat A Z e → False) :
    Sat A.neg Y e := by
  intro U f m a
  obtain ⟨Z,u,x,y,z,_,fix⟩ := sv.recover r m
  have t := a.sub z
  rw [v.undo sz fix] at t
  exact ban Z x y t

theorem Refutes.cut (p : Refutes (A::Γ)) (m : Refutes (A.neg::Γ)) : Refutes Γ := by
  obtain ⟨a,p⟩ := p
  obtain ⟨b,m⟩ := m
  refine ⟨a+b+high g+rank A+1,?_⟩
  intro q c W e hc hh hx he t
  obtain ⟨Y,y,d,_,sv⟩ := W.save (by omega)
  have l := y.le
  have na : Sat A.neg Y e := by
    apply sv.neg (by omega) (by omega) he
    intro Z hz i r
    have lz := i.le
    exact p Z e (by omega) (by omega) (by omega) (he.incl i) ((t.incl i).add r)
  exact m Y e (by omega) (by omega) (by omega) (he.incl y) ((t.incl y).add na)

theorem Refutes.thin (t : Refutes Δ) (s : ∀ a ∈ Δ, a ∈ Γ) : Refutes Γ := by
  obtain ⟨a,t⟩ := t
  exact ⟨a,fun _ _ W e c h x v p => t W e c h x v (fun f hf => p f (s f hf))⟩

theorem Refutes.now (bad : ∀ ⦃q c⦄ (W : World q c) (e : Env q c g),
    Wf W e → TrueAll Γ W e → False) : Refutes Γ :=
  ⟨0,fun _ _ W e _ _ _ => bad W e⟩

theorem Refutes.clash (a : A ∈ Γ) (b : A.neg ∈ Γ) : Refutes Γ :=
  now fun _ _ _ _ _ t => (t _ b).conflict (t _ a)

theorem Refutes.dn (n : A.neg.neg ∈ Γ) (a : Refutes (A::Γ)) : Refutes Γ :=
  a.cut (clash (.head _) (.tail _ n))

theorem Refutes.pair (m : A.conj C ∈ Γ) (ac : Refutes (A::C::Γ)) : Refutes Γ := by
  obtain ⟨a,p⟩ := ac
  refine ⟨a,?_⟩
  intro q c W e hc hh hx he t
  exact p W e hc hh hx he ((t.add (t _ m).2).add (t _ m).1)

theorem Refutes.branch (m : (A.conj C).neg ∈ Γ) (a : Refutes (A.neg::Γ))
    (b : Refutes (C.neg::Γ)) : Refutes Γ := by
  refine cut (A:=A) (cut (A:=C) (now ?_) (b.thin ?_)) a
  · intro q c W e he t
    exact (t.tail.tail _ m).conflict ⟨t.tail.head,t.head⟩
  · intro D hd
    rcases List.mem_cons.mp hd with rfl|l
    · exact .head _
    · exact .tail _ (.tail _ l)

theorem Refutes.fresh {D : Form (k::g)} (a : Form.ex k D ∈ Γ)
    (p : Refutes (D::more k Γ)) : Refutes Γ := by
  obtain ⟨r,p⟩ := p
  refine ⟨r,?_⟩
  intro q c W e hc hh hx he t
  obtain ⟨v,b,s⟩ := t _ a
  exact p W (push e v) hc hh hx (he.push b) ((t.push _).add s)

theorem Refutes.useAt {D : Form (k::g)} (x : V g k) (a : (Form.ex k D).neg ∈ Γ)
    (p : Refutes ((D.atV x).neg::Γ)) : Refutes Γ := by
  refine cut (A:=D.atV x) (now ?_) p
  intro q c W e he t
  exact (t.tail _ a).conflict ⟨e x,he x,(sat_atV D x).mp t.head⟩

theorem Refutes.arithmetic (m : ∀ v : VN g → Nat, (∀ a, Form.ar a ∈ Γ → a v) →
    (∀ a, (Form.ar a).neg ∈ Γ → ¬ a v) → False) : Refutes Γ := by
  refine now ?_
  intro q c W e he t
  exact m (nums e) (fun _ h => t _ h) (fun _ h => (t _ h).conflict)

theorem Refutes.replace {D : Form (n::g)} {x y : VN g}
    (equal : eqF x y ∈ Γ) (a : D.atV x ∈ Γ)
    (p : Refutes (D.atV y::Γ)) : Refutes Γ := by
  obtain ⟨r,p⟩ := p
  refine ⟨r,?_⟩
  intro q c W e hc hh hx he t
  have eq : e x = e y := t _ equal
  have u := (sat_atV D x).mp (t _ a)
  rw [eq] at u
  exact p W e hc hh hx he (t.add ((sat_atV D y).mpr u))

end
end BBZ
