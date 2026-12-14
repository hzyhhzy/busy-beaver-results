import SyntaxO

/-! Extensionality is handled by a proof transformation. At each positive input level,
    membership is saturated under the equality defined at the preceding level.
    All arguments below are in terms of finite proofs in the raw calculus. -/
set_option autoImplicit false
namespace FiniteTypes
open Lev
variable {g h l : Ctx} {i k : Lev}

theorem Form.ident (a : Form g) (ρ : Ren g g) (e : ∀ {i} (v : V g i), ρ v = v) :
    a.ren ρ = a := by
  induction a with
  | ar | mem => simp only [ren,e]
  | neg _ ih => rw [ren,ih ρ e]
  | conj _ _ h k => rw [ren,h ρ e,k ρ e]
  | ex k _ ih =>
    rw [ren,ih (lift k ρ)]
    intro i v; cases v with
    | z => rfl
    | s w => exact congrArg V.s (e w)

theorem Form.comp (a : Form g) (ρ : Ren g h) (σ : Ren h l) (τ : Ren g l)
    (e : ∀ {i} (v : V g i), σ (ρ v) = τ v) :
    (a.ren ρ).ren σ = a.ren τ := by
  induction a generalizing h l with
  | ar | mem => simp only [ren,e]
  | neg _ ih => rw [ren,ren,ih ρ σ τ e,ren]
  | conj _ _ m n => rw [ren,ren,m ρ σ τ e,n ρ σ τ e,ren]
  | ex k _ ih =>
    rw [ren,ren,ren,ih (lift k ρ) (lift k σ) (lift k τ)]
    intro i v; cases v with
    | z => rfl
    | s w => exact congrArg V.s (e w)

theorem Form.undo (a : Form g) (x : V g k) : (a.up k).atV x = a := by
  rw [atV,up,comp a _ _ (fun v => v) (by intros;rfl),ident _ _ (by intros;rfl)]

theorem Form.liftUp (a : Form g) (ρ : Ren g h) (k : Lev) :
    (a.ren ρ).up k = a.ren (fun v => V.s (j:=k) (ρ v)) :=
  comp _ _ _ _ (fun _ => rfl)

/-- Raw membership may distinguish names. Saturate it by representatives,
    decreasing the level at every recursive call. -/
def belongs : {g : Ctx} → {k : Lev} → V g (pwr k) → V g k → Form g
  | _, n, x, i => .mem x i
  | _, pwr i, u, x =>
      .ex (pwr i) (.conj (.all i (.iffF (belongs (.s (.s x)) .z)
        (belongs (.s .z) .z))) (.mem (.s u) .z))

def same (x y : V g (pwr k)) : Form g :=
  .all k (.iffF (.mem (.s x) .z) (.mem (.s y) .z))

def equivName (x y : V g (pwr k)) : Form g :=
  .all k (.iffF (belongs (.s x) .z) (belongs (.s y) .z))

theorem belongs_pwr (u : V g (pwr (pwr k))) (x : V g (pwr k)) :
    belongs u x = .ex (pwr k) (.conj (equivName (.s x) .z) (.mem (.s u) .z)) := rfl

theorem belongs_ren (ρ : Ren g h) (y : V g (pwr k)) (x : V g k) :
    (belongs y x).ren ρ = belongs (ρ y) (ρ x) := by
  induction k generalizing g h with
  | n => rfl
  | pwr k ih =>
    simp only [belongs_pwr,equivName,Form.all,Form.iffF,Form.imp,Form.ren,ih,lift]

theorem equiv_ren (ρ : Ren g h) (x y : V g (pwr k)) :
    (equivName x y).ren ρ = equivName (ρ x) (ρ y) := by
  simp only [equivName,Form.all,Form.iffF,Form.imp,Form.ren,belongs_ren,lift]

def tr : {g : Ctx} → Form g → Form g
  | _, .ar a => .ar a
  | _, .mem y x => belongs y x
  | _, .neg a => .neg (tr a)
  | _, .conj a b => .conj (tr a) (tr b)
  | _, .ex k a => .ex k (tr a)

theorem tr_same (x y : V g (pwr k)) : tr (same x y) = equivName x y := rfl

theorem tr_ren (a : Form g) (ρ : Ren g h) :
    tr (a.ren ρ) = (tr a).ren ρ := by
  induction a generalizing h with
  | ar => rfl
  | mem y x => exact (belongs_ren ρ y x).symm
  | neg a ih => rw [Form.ren,tr,ih,tr,Form.ren]
  | conj a b u v => rw [Form.ren,tr,u,v,tr,Form.ren]
  | ex k a ih => rw [Form.ren,tr,ih,tr,Form.ren]

theorem tr_more (Γ : Hyps g) (k) : (more k Γ).map tr = more k (Γ.map tr) := by
  simp only [more,List.map_map,Function.comp_def,Form.up,tr_ren]

def Open (Γ : Hyps g) := ¬ Close Γ
namespace Open
variable {Γ Δ : Hyps g} {a b : Form g}

theorem sub (s : Open Γ) (i : ∀ a, a ∈ Δ → a ∈ Γ) : Open Δ :=
  fun h => s (.thin i h)
theorem split (s : Open Γ) (a : Form g) : Open (a::Γ) ∨ Open (a.neg::Γ) :=
  Classical.or_iff_not_imp_left.mpr fun u v => s (.cut a (Classical.byContradiction u) v)
theorem clash (s : Open Γ) (ha : a ∈ Γ) (hb : a.neg ∈ Γ) : False :=
  s (.clash a ha hb)
theorem dbl (s : Open Γ) (i : a.neg.neg ∈ Γ) : Open (a::Γ) := fun h => s (.dn i h)
theorem pair (s : Open Γ) (i : a.conj b ∈ Γ) : Open (a::b::Γ) := fun h => s (.pair i h)
theorem either (s : Open Γ) (i : (a.conj b).neg ∈ Γ) :
    Open (a.neg::Γ) ∨ Open (b.neg::Γ) :=
  Classical.or_iff_not_imp_left.mpr fun u v => s (.branch i (Classical.byContradiction u) v)

theorem fresh (s : Open Γ) {u : Form (k::g)} (i : Form.ex k u ∈ Γ) :
    Open (u::more k Γ) := fun h => s (.fresh i h)
theorem use (s : Open Γ) {u : Form (k::g)} (i : (Form.ex k u).neg ∈ Γ) (x : V g k) :
    Open ((u.atV x).neg::Γ) := fun h => s (.useAt x i h)
theorem every (s : Open Γ) {u : Form (k::g)} (i : Form.all k u ∈ Γ) (x : V g k) :
    Open (u.atV x::Γ) :=
  (s.use (u:=u.neg) i x).dbl (a:=u.atV x) List.mem_cons_self
    |>.sub (by intro a h; simp only [List.mem_cons] at *; grind only)
theorem failAll (s : Open Γ) {u : Form (k::g)} (i : (Form.all k u).neg ∈ Γ) :
    Open (u.neg::more k Γ) := by
  have h := (s.dbl (a:=Form.ex k u.neg) i).fresh (u:=u.neg) List.mem_cons_self
  exact h.sub (by intro a m; simp only [more,List.map_cons,List.mem_cons] at *; grind only)

theorem failIff (s : Open Γ) (i : (Form.iffF a b).neg ∈ Γ) :
    Open (a::b.neg::Γ) ∨ Open (b::a.neg::Γ) := by
  rcases s.either (a:=Form.imp a b) (b:=Form.imp b a) i with h|h
  · left
    have u := (h.dbl (a:=a.conj b.neg) List.mem_cons_self).pair
      (a:=a) (b:=b.neg) List.mem_cons_self
    exact u.sub (by intro c m;simp only [List.mem_cons] at *;grind only)
  right
  have u := (h.dbl (a:=b.conj a.neg) List.mem_cons_self).pair
    (a:=b) (b:=a.neg) List.mem_cons_self
  exact u.sub (by intro c m;simp only [List.mem_cons] at *;grind only)

theorem forbid (s : Open Γ) (i : Form.imp a b ∈ Γ) (ha : a ∈ Γ) (hb : b.neg ∈ Γ) :
    False := by
  rcases s.either (a:=a) (b:=b.neg) i with h|h
  · exact h.clash (List.mem_cons_of_mem _ ha) List.mem_cons_self
  · exact h.clash (List.mem_cons_of_mem _ hb) List.mem_cons_self

theorem agree (s : Open Γ) (i : Form.iffF a b ∈ Γ) :
    (a ∈ Γ → b.neg ∈ Γ → False) ∧ (b ∈ Γ → a.neg ∈ Γ → False) := by
  have t := s.pair (a:=Form.imp a b) (b:=Form.imp b a) i
  exact ⟨fun l u => t.forbid (a:=a) (b:=b) List.mem_cons_self
    (by simp [l]) (by simp [u]),fun l u => t.forbid (a:=b) (b:=a)
      (by simp) (by simp [l]) (by simp [u])⟩
end Open
end FiniteTypes
