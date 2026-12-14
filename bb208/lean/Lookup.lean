import Fold

/-! Verification of inverse lookup and the table built on a return. -/
set_option autoImplicit false
namespace BBZ.Head
noncomputable section
variable {A : Cand} {e : Env} {j x m a : Nat} {r t q : J} {W V : JT} {b : Nat → Nat}

theorem Real.skip3 (p : Has e (.var j) A) (v w z : Cl) :
    Has (v::w::z::e) (.var (j+3)) A := ((p.there z).there w).there v
theorem Real.skip5 (p : Has e (.var j) A) (s u v w z : Cl) :
    Has (s::u::v::w::z::e) (.var (j+5)) A := ((p.skip3 v w z).there u).there s

theorem scan_step (hx : Has e 0 (Num x)) (hf : Has e 10 (Fn r.f)) (hl : Has e 6 (Num t.k))
    (q : J) (a : Nat) : Has e scanTerm (rowC q id (Num a) (Num (probe r t x a q))) := by
  apply lam; intro y _
  apply lam; intro j hj
  apply lam; intro s hs
  apply lam; intro p hp
  apply lam; intro u hu
  let g := u::p::s::j::y::e
  have xx : Has g 5 (Num x) := hx.skip5 _ _ _ _ _
  have f : Has g 15 (Fn r.f) := hf.skip5 _ _ _ _ _
  have l : Has g 11 (Num t.k) := hl.skip5 _ _ _ _ _
  have sj : Has g 2 (Num q.k) := lookup (j:=2) rfl hs
  have py : Has g 1 (Fn q.f) := lookup (j:=1) rfl hp
  have yj : Has g 3 (Num q.birth) := lookup (j:=3) rfl hj
  have tag : Has g (1 ⬝ 3) (Num q.tag) := ap (py.special _) yj
  have z : Has g (15 ⬝ (1 ⬝ 3)) (Num (r.f q.tag)) := ap (f.special _) tag
  have v : Has g 0 (Num a) := hu.here _
  unfold probe
  rcases Nat.lt_trichotomy (r.f q.tag) x with lt|eq|gt
  · rw [if_neg (fun h => Nat.ne_of_lt lt h.1)]
    exact yes xx z lt v
  · apply no xx z (Nat.le_of_eq eq.symm)
    apply no z xx (Nat.le_of_eq eq)
    by_cases h : q.k < t.k
    · rw [if_pos (show Finds r t x q from ⟨eq,h⟩)]
      exact yes l sj h tag
    · rw [if_neg (fun k => h k.2)]
      exact no l sj (Nat.le_of_not_lt h) v
  · rw [if_neg (fun h => Nat.ne_of_lt gt h.1.symm)]
    exact no xx z (Nat.le_of_lt gt) (yes z xx gt v)

theorem scan_spec (hx : Has e 0 (Num x)) (hf : Has e 10 (Fn r.f)) (hl : Has e 6 (Num t.k))
    (V : JT) (a) : spec V id (.close scanTerm e) (Num a)
      (Num (V.foldl (probe r t x) a)) := by
  induction V generalizing a with
  | nil => exact spec_zero.mpr rfl
  | cons q V ih => exact spec_cons.mpr ⟨_,scan_step hx hf hl q a,ih _⟩

theorem shift_ok (hb : Has e 1 (Fn b)) (hv : Has e 12 (Table r.src))
    (hf : Has e 9 (Fn r.f)) (hi : Has e 6 (Num t.birth)) (hl : Has e 5 (Num t.k))
    (hm : Has e 3 (Num m)) : Has e shiftTerm (Fn (b ∘ transport r t m)) := by
  apply universal; intro x
  apply lam; intro z hz
  have xx : Has (z::e) 0 (Num x) := hz.here _
  apply ap ((hb.there _).special (transport r t m x))
  unfold transport
  by_cases h : x < t.birth
  · rw [if_pos h]
    exact yes (hi.there _) xx h xx
  · rw [if_neg h]
    exact no (hi.there _) xx (Nat.le_of_not_lt h)
      (tableApp (hv.there _) (power (hm.there _) xx) identity_fn
        (scan_spec xx (hf.there _) (hl.there _) _ _))

theorem copy_ok (hw : Has e 12 (Table W)) (hv : Has e 9 (Table r.src))
    (hf : Has e 6 (Fn r.f)) (hi : Has e 3 (Num t.birth)) (hl : Has e 2 (Num t.k))
    (hm : Has e 0 (Num m)) : Has e copyTerm (Table (copyJ W r t m)) := by
  apply tableLam
  intro y b c f P Q hy hb h
  obtain ⟨M,a,k⟩ := spec_append.mp h
  have l := spec_copy.mp k
  let g := c::b::y::e
  have I : Has g 2 P := lookup (j:=2) rfl hy
  have B : Has g 1 (Fn f) := lookup (j:=1) rfl hb
  have v : Has g 12 (Table r.src) := hv.skip3 _ _ _
  have u : Has g (12 ⬝ 2 ⬝ 1 ⬝ 0) M := tableApp v I B (spec_var (j:=0) a rfl)
  have s := shift_ok B v (hf.skip3 _ _ _) (hi.skip3 _ _ _) (hl.skip3 _ _ _) (hm.skip3 _ _ _)
  exact tableApp (hw.skip3 _ _ _) u s (spec_var (j:=0) l rfl)

end
end BBZ.Head
