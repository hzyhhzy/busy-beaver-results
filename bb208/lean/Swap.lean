import Exchange
set_option autoImplicit false
namespace FiniteTypes
open Lev
variable {g h l : Ctx} {k : Lev}

structure Match (Γ : Hyps h) (ρ σ : Ren g h) : Prop where
  num (i : V g n) : ρ i = σ i
  sets {i : Lev} (x : V g (pwr i)) : Alias Γ (ρ x) (σ x)

variable {ρ σ : Ren g h} {Γ : Hyps h}
theorem Match.add (m : Match Γ ρ σ) (a : Form h) : Match (a::Γ) ρ σ :=
  ⟨m.num,fun i => (m.sets i).add a⟩
theorem Match.inv (m : Match Γ ρ σ) : Match Γ σ ρ :=
  ⟨fun i => (m.num i).symm,fun i => (m.sets i).sym⟩
theorem Match.push (m : Match Γ ρ σ) (k) :
    Match (more k Γ) (lift k ρ) (lift k σ) := by
  constructor
  · intro i
    cases i with
    | z => rfl
    | s i => exact congrArg V.s (m.num i)
  · intro j i
    cases i with
    | z => exact .refl _
    | s i => exact (m.sets i).up k

theorem again (a : Form (k::g)) : (a.ren (keepArg k k)).atV .z = a := by
  rw [Form.atV,Form.comp a _ _ (fun v => v),Form.ident _ _ (by intros;rfl)]
  intro i v; cases v <;> rfl

theorem swap (a : Form g) (s : Open Γ) (m : Match Γ ρ σ)
    (u : (tr a).ren ρ ∈ Γ) (v : ((tr a).ren σ).neg ∈ Γ) : False := by
  induction a generalizing h with
  | ar a =>
    simp only [tr,Form.ren,m.num] at u v
    exact s.clash u v
  | @mem g i y x =>
    simp only [tr,belongs_ren] at u v
    cases i with
    | n =>
      rw [m.num] at u
      exact ((m.sets y).matchAt (σ x) Γ (fun _ h => h) s).1 u v
    | pwr j =>
      rcases s.split (belongs (σ y) (ρ x)) with l|l
      · exact ((m.sets x).add _).family l (u:=σ y) List.mem_cons_self (List.mem_cons_of_mem _ v)
      exact ((m.sets y).matchAt (ρ x) _ (fun _ h => List.mem_cons_of_mem _ h) l).1
        (List.mem_cons_of_mem _ u) List.mem_cons_self
  | neg a ih =>
    simp only [tr,Form.ren] at u v
    exact ih (s.dbl v) (m.inv.add _) List.mem_cons_self (List.mem_cons_of_mem _ u)
  | conj a b p q =>
    simp only [tr,Form.ren] at u v
    have s' := s.pair u
    rcases s'.either (a:=(tr a).ren σ) (b:=(tr b).ren σ)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ v)) with l|l
    · exact p l (((m.add _).add _).add _) (by simp) List.mem_cons_self
    · exact q l (((m.add _).add _).add _) (by simp) List.mem_cons_self
  | @ex g k a ih =>
    simp only [tr,Form.ren] at u v
    have s' := s.fresh u
    let B := (tr a).ren (lift k σ)
    have l := s'.use (u:=B.ren (keepArg k k))
      (List.mem_cons_of_mem _ (more_mem k v)) .z
    rw [again] at l
    exact ih l (((m.push k).add _).add _) (by simp) List.mem_cons_self

end FiniteTypes
