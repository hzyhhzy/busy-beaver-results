import Lookup

/-! The two nested folds in the first loop of T. -/
set_option autoImplicit false
namespace BBZ.Head
noncomputable section

variable {W V : JT} {m n y : Nat} {e : Env} {r t : J} {ts : JT} {p : E}

def Outer (W : JT) (m : Nat) (V : JT) (y : Nat) := ∀ e,
  Master (.close 3 e) → Has e 2 (Table W) →
    spec V id (.close rowTerm e) (Num m) (Num y)

def Inner (W : JT) (m : Nat) (r : J) (ts : JT) (y : Nat) := ∀ e,
  Master (.close 8 e) → Has e 7 (Table W) → Has e 4 (Table r.src) →
  Has e 2 (Num r.k) → Has e 1 (Fn r.f) →
    spec ts id (.close pairTerm e) (Num m) (Num y)

theorem masterBelow {i} (a : Master (.close (.var i) e)) (x : Cl) :
    Master (.close (.var (i+1)) (x::e)) := fun _ h => (a _ h).there _
theorem masterFive {i} (a : Master (.close (.var i) e)) (s u v w z : Cl) :
    Master (.close (.var (i+5)) (s::u::v::w::z::e)) := fun _ h => (a _ h).skip5 _ _ _ _ _

theorem pair_ok (h : if Fires r t then Call (copyJ W r t m) (m^m) r.k n else n = m)
    (ht : Master (.close 8 e)) (hw : Has e 7 (Table W)) (hv : Has e 4 (Table r.src))
    (hk : Has e 2 (Num r.k)) (hf : Has e 1 (Fn r.f)) :
    Has e pairTerm (rowC t id (Num m) (Num n)) := by
  apply lam; intro z _
  apply lam; intro i hi
  apply lam; intro l hl
  apply lam; intro g hg
  apply lam; intro a ha
  let b := a::g::l::i::z::e
  have F : Has b 6 (Fn r.f) := hf.skip5 _ _ _ _ _
  have G : Has b 1 (Fn t.f) := lookup (j:=1) rfl hg
  have I : Has b 3 (Num t.birth) := lookup (j:=3) rfl hi
  have L : Has b 2 (Num t.k) := lookup (j:=2) rfl hl
  have M : Has b 0 (Num m) := ha.here _
  have fi := ap (F.special _) I
  have gi := ap (G.special _) I
  by_cases h1 : t.birth < r.f t.birth
  · rw [if_neg (fun x => Nat.not_lt_of_le x.1 h1)] at h
    rw [h]; exact yes fi I h1 M
  have u := Nat.le_of_not_lt h1
  apply no fi I u
  by_cases h2 : t.birth < t.tag
  · rw [if_neg (fun x => Nat.not_lt_of_le x.2 h2)] at h
    rw [h]; exact yes gi I h2 M
  have v := Nat.le_of_not_lt h2
  rw [if_pos (show Fires r t from ⟨u,v⟩)] at h
  apply no gi I v
  have copy := copy_ok (hw.skip5 _ _ _ _ _) (hv.skip5 _ _ _ _ _) F I L M
  have self : Master (.close 13 b) := masterFive ht _ _ _ _ _
  exact ap (ap (ap (selfApp h self) copy) (power M M)) (hk.skip5 _ _ _ _ _)

theorem inner_cons (h : if Fires r t then Call (copyJ W r t m) (m^m) r.k n else n = m)
    (rest : Inner W n r ts y) : Inner W m r (t::ts) y := by
  intro e ht hw hv hk hf
  exact spec_cons.mpr ⟨_,pair_ok h ht hw hv hk hf,rest e ht hw hv hk hf⟩

theorem outer_cons (head : Inner W m r r.src n) (rest : Outer W n V y) :
    Outer W m (r::V) y := by
  intro e ht hw
  apply spec_cons.mpr
  refine ⟨_,?_,rest e ht hw⟩
  apply lam; intro v hv
  apply lam; intro a _
  apply lam; intro k hk
  apply lam; intro f hf
  apply lam; intro u hu
  let b := u::f::k::a::v::e
  have T : Master (.close 8 b) := masterFive ht _ _ _ _ _
  have H : Has b 4 (Table r.src) := lookup (j:=4) rfl hv
  have K : Has b 2 (Num r.k) := lookup (j:=2) rfl hk
  have F : Has b 1 (Fn r.f) := lookup (j:=1) rfl hf
  exact tableApp H (hu.here _) identity_fn (head _ T (hw.skip5 _ _ _ _ _) H K F)

theorem loop_ok (loop : Outer W m W y) (ht : Master (.close 3 e))
    (hw : Has e 2 (Table W)) (hn : Has e 1 (Num m)) : Has e loopTerm (Num y) :=
  tableApp hw hn identity_fn (loop _ ht hw)

end
end BBZ.Head
