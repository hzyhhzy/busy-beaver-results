import Quotient
set_option autoImplicit false
namespace FiniteTypes
open Lev
variable {g h : Ctx} {Γ Δ : Hyps g} {κ : Lev} {x y z : V g (pwr κ)}

theorem more_mem {a : Form g} (k : Lev) (i : a ∈ Γ) : a.up k ∈ more k Γ :=
  List.mem_map.mpr ⟨a,i,rfl⟩

inductive Alias (Γ : Hyps g) : V g (pwr κ) → V g (pwr κ) → Prop where
  | refl (x : V g (pwr κ)) : Alias Γ x x
  | atom {x y : V g (pwr κ)} : equivName x y ∈ Γ → Alias Γ x y
  | sym {x y : V g (pwr κ)} : Alias Γ x y → Alias Γ y x
  | join {x y z : V g (pwr κ)} : Alias Γ x y → Alias Γ y z → Alias Γ x z

theorem Alias.add (e : Alias Γ x y) (a : Form g) : Alias (a::Γ) x y := by
  induction e with
  | refl => exact .refl _
  | atom h => exact .atom (List.mem_cons_of_mem _ h)
  | sym _ u => exact .sym u
  | join _ _ u v => exact .join u v

theorem Alias.up (e : Alias Γ x y) (k) : Alias (more k Γ) (.s x) (.s y) := by
  induction e with
  | refl => exact .refl _
  | atom h =>
    apply Alias.atom
    have w := more_mem k h
    rw [Form.up,equiv_ren] at w
    exact w
  | sym _ u => exact .sym u
  | join _ _ u v => exact .join u v

theorem Alias.matchAt (e : Alias Γ x y) (i : V g κ) :
    ∀ Δ, (∀ a, a ∈ Γ → a ∈ Δ) → Open Δ →
    (belongs x i ∈ Δ → (belongs y i).neg ∈ Δ → False) ∧
    (belongs y i ∈ Δ → (belongs x i).neg ∈ Δ → False) := by
  induction e with
  | refl => exact fun _ _ s => ⟨s.clash,s.clash⟩
  | @atom x y h =>
    intro Δ m s
    have l := s.every (u:=Form.iffF (belongs (.s x) .z) (belongs (.s y) .z)) (m _ h) i
    simp only [Form.atV, Form.iffF, Form.imp, Form.ren, belongs_ren, plug] at l
    change Open (Form.iffF (belongs x i) (belongs y i)::Δ) at l
    have k := l.agree (a:=belongs x i) (b:=belongs y i) List.mem_cons_self
    exact ⟨fun u v => k.1 (by simp [u]) (by simp [v]),fun u v => k.2 (by simp [u]) (by simp [v])⟩
  | sym _ ih =>
    intro Δ m s
    exact And.symm (ih Δ m s)
  | @join x y z _ _ p q =>
    intro Δ m s
    constructor
    · intro u v
      rcases s.split (belongs y i) with l|l
      · exact (q _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).1
          List.mem_cons_self (by simp [v])
      exact (p _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).1
        (by simp [u]) List.mem_cons_self
    · intro u v
      rcases s.split (belongs y i) with l|l
      · exact (p _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).2
          List.mem_cons_self (by simp [v])
      exact (q _ (fun _ a => List.mem_cons_of_mem _ (m _ a)) l).2
        (by simp [u]) List.mem_cons_self

theorem Alias.noDiff (e : Alias Γ x y) (s : Open Γ) (h : (equivName x y).neg ∈ Γ) : False := by
  have w := s.failAll (u:=Form.iffF (belongs (.s x) .z) (belongs (.s y) .z)) h
  rcases w.failIff (a:=belongs (.s x) .z) (b:=belongs (.s y) .z) List.mem_cons_self with l|l
  · exact ((e.up κ).matchAt .z _ (by intro a i; simp [i]) l).1 (by simp) (by simp)
  exact ((e.up κ).matchAt .z _ (by intro a i; simp [i]) l).2 (by simp) (by simp)

theorem direct (s : Open Γ) {u : V g (pwr (pwr κ))} (h : Form.mem u x ∈ Γ)
    (b : (belongs u x).neg ∈ Γ) : False := by
  have w := s.use (u:=Form.conj (equivName (.s x) .z) (.mem (.s u) .z)) b x
  simp only [Form.atV,Form.ren,equiv_ren,plug] at w
  rcases w.either (a:=equivName x x) (b:=.mem u x) List.mem_cons_self with l|l
  · exact (Alias.refl x).noDiff l List.mem_cons_self
  exact l.clash (by simp [h]) (List.mem_cons_self (a:=(Form.mem u x).neg))

theorem Alias.family (e : Alias Γ x y) (s : Open Γ) {u : V g (pwr (pwr κ))}
    (h : belongs u x ∈ Γ) (b : (belongs u y).neg ∈ Γ) : False := by
  let A : Form ((pwr κ)::g) := (equivName (.s x) .z).conj (.mem (.s u) .z)
  have l := (s.fresh (u:=A) h).pair (a:=equivName (.s x) .z) (b:=.mem (.s u) .z) List.mem_cons_self
  have j := more_mem (pwr κ) b
  rw [Form.up,Form.ren,belongs_ren] at j
  change (belongs (.s u) (.s y)).neg ∈ more (pwr κ) Γ at j
  have a := l.use (u:=Form.conj (equivName (.s (.s y)) .z) (.mem (.s (.s u)) .z)) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ j))) .z
  simp only [Form.atV,Form.ren,equiv_ren,plug] at a
  rcases a.either (a:=equivName (.s y) .z) (b:=.mem (.s u) .z) List.mem_cons_self with p|p
  · apply Alias.noDiff _ p List.mem_cons_self
    exact ((((((e.up (pwr κ)).add _).add _).add _).add _).add _).sym.join (.atom (by simp))
  exact p.clash (a:=.mem (.s u) .z) (by simp) (by simp)
end FiniteTypes
