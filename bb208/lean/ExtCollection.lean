import Swap
set_option autoImplicit false
namespace FiniteTypes
open Lev
variable {g h : Ctx} {Γ : Hyps h} {κ : Lev} {y : V h (pwr (pwr κ))}

def spec (y : V h (pwr (pwr κ))) (a : Form ((pwr κ)::h)) :=
  Form.all (pwr κ) (.iffF (.mem (.s y) .z) a)
def liftedSpec (y : V h (pwr (pwr κ))) (a : Form ((pwr κ)::h)) :=
  Form.all (pwr κ) (.iffF (belongs (.s y) .z) a)

theorem specUp {a : Form ((pwr κ)::h)} {k} (m : spec y a ∈ Γ) :
    spec (.s y) (a.ren (keepArg (pwr κ) k)) ∈ more k Γ :=
  more_mem k m

theorem atTop {a : Form ((pwr κ)::h)} {Δ : Hyps ((pwr κ)::h)} {u : V ((pwr κ)::h) (pwr (pwr κ))}
    (s : Open Δ) (m : spec u (a.ren (keepArg (pwr κ) (pwr κ))) ∈ Δ) :
    Open (Form.iffF (.mem u .z) a::Δ) := by
  have h : Open (Form.iffF (.mem u .z) ((a.ren (keepArg (pwr κ) (pwr κ))).atV .z)::Δ) :=
    s.every (u:=Form.iffF (.mem (.s u) .z) (a.ren (keepArg (pwr κ) (pwr κ)))) m .z
  rw [again] at h
  exact h

theorem liftFam (a : Form ((pwr κ)::g)) (ρ : Ren g h) (s : Open Γ)
    (u : spec y ((tr a).ren (lift (pwr κ) ρ)) ∈ Γ)
    (v : (liftedSpec y ((tr a).ren (lift (pwr κ) ρ))).neg ∈ Γ) : False := by
  let B := (tr a).ren (lift (pwr κ) ρ)
  let x : V ((pwr κ)::h) (pwr κ) := .z
  let z : V ((pwr κ)::h) (pwr (pwr κ)) := .s y
  let C := (belongs z x).iffF B
  have l : Open (C.neg :: more (pwr κ) Γ) := s.failAll (u:=C) v
  have m : spec z (B.ren (keepArg (pwr κ) (pwr κ))) ∈ more (pwr κ) Γ := specUp u
  rcases l.failIff (a:=belongs z x) (b:=B) List.mem_cons_self with p|p
  · let Δ := belongs z x::B.neg::C.neg::more (pwr κ) Γ
    have i : spec z (B.ren (keepArg (pwr κ) (pwr κ))) ∈ Δ := by simp [Δ,m]
    let H := (equivName (V.s (j:=(pwr κ)) x) .z).conj (.mem (.s z) .z)
    have k := (p.fresh (u:=H) List.mem_cons_self).pair
      (a:=equivName (.s x) .z) (b:=.mem (.s z) .z) List.mem_cons_self
    let L := B.ren (keepArg (pwr κ) (pwr κ))
    let R := Form.mem (V.s (j:=(pwr κ)) z) .z
    have m' : spec (V.s z) (L.ren (keepArg (pwr κ) (pwr κ))) ∈ more (pwr κ) Δ := specUp i
    have t := atTop (a:=L) (u:=.s z) k
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m')))
    rcases t.split L with w|w
    · have nr : (B.up (pwr κ)).neg ∈ more (pwr κ) Δ := more_mem (pwr κ) (a:=B.neg) (by simp [Δ])
      let Θ := L::R.iffF L::equivName (.s x) .z::R::H::more (pwr κ) Δ
      have m₁ : L ∈ Θ := List.mem_cons_self
      have m₂ : (B.up (pwr κ)).neg ∈ Θ := by simp [Θ,nr]
      let α : Ren ((pwr κ)::g) ((pwr κ)::(pwr κ)::h) := fun v => keepArg (pwr κ) (pwr κ) (lift (pwr κ) ρ v)
      let β : Ren ((pwr κ)::g) ((pwr κ)::(pwr κ)::h) := fun v => V.s (lift (pwr κ) ρ v)
      unfold L B at m₁
      rw [Form.comp _ _ _ α (by intros;rfl)] at m₁
      unfold B at m₂
      rw [Form.liftUp] at m₂
      apply swap a w (ρ:=α) (σ:=β) _ m₁ m₂
      constructor
      · intro j;cases j;rfl
      · intro l j;cases j with
        | z => exact Alias.sym (.atom (by simp [α,β,keepArg,lift,x]))
        | s => exact .refl _
    exact (w.agree (a:=R) (b:=L) (by simp [R])).1 (by simp [R]) List.mem_cons_self
  · have t := atTop (a:=B) (u:=z) p
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ m)))
    rcases t.split (.mem z .z) with w|w
    · exact direct w List.mem_cons_self (by simp [x])
    exact (w.agree (a:=.mem z .z) (b:=B) (by simp)).2 (by simp) List.mem_cons_self

theorem liftCollection (a : Form ((pwr κ)::g)) {Γ : Hyps g} (s : Open Γ) :
    Open (tr (setDef a)::more (pwr (pwr κ)) Γ) := by
  have w : Open (setDef (tr a)::more (pwr (pwr κ)) Γ) := fun h => s (.collect _ h)
  have eq : tr (setDef a) = liftedSpec .z ((tr a).ren (keepArg (pwr κ) (pwr (pwr κ)))) := by
    simp only [setDef,Form.all,Form.iffF,Form.imp,tr,tr_ren];rfl
  rw [eq]
  rcases w.split (liftedSpec .z ((tr a).ren (keepArg (pwr κ) (pwr (pwr κ))))) with l|l
  · exact l.sub (by intro b i; simp only [List.mem_cons] at *;grind only)
  exact (liftFam a (wk (pwr (pwr κ))) (y:=.z) l
    (List.mem_cons_of_mem _ List.mem_cons_self) List.mem_cons_self).elim
end FiniteTypes
