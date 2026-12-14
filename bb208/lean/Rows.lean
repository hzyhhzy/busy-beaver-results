import Std

/-! A position is an index in a finite table. A row remembers the entire
    earlier table, a level, and how the earlier positions are represented. -/
set_option autoImplicit false
namespace BBZ

inductive Row where
  | mk (k : Nat) (src : List Row) (f : Nat → Nat)
abbrev Tab := List Row

def Row.k : Row → Nat | .mk k _ _ => k
def Row.src : Row → Tab | .mk _ B _ => B
def Row.f : Row → Nat → Nat | .mk _ _ f => f

@[simp] theorem Row.mk_k (k B f) : (mk k B f).k = k := rfl
@[simp] theorem Row.mk_src (k B f) : (mk k B f).src = B := rfl
@[simp] theorem Row.mk_f (k B f) : (mk k B f).f = f := rfl
@[simp] theorem Row.eta (a : Row) : mk a.k a.src a.f = a := by cases a; rfl

def cell (A : Tab) (i : Nat) : Row := A[i]?.getD (.mk 0 [] id)
def level (A : Tab) (i : Nat) : Nat := (cell A i).k
def Home (A : Tab) (i : Nat) : Prop := (cell A i).src.length = i
instance (A i) : Decidable (Home A i) := inferInstanceAs (Decidable (_ = i))

def Row.shift (g : Nat → Nat) (a : Row) := Row.mk a.k a.src (g ∘ a.f)
def glue (B A : Tab) (g : Nat → Nat) : Tab := B ++ A.map (Row.shift g)
def put (k : Nat) (A : Tab) := A ++ [Row.mk k A id]
def grow (k : Nat) (A : Tab) : Nat → Tab
  | 0 => A
  | j+1 => put k (grow k A j)

variable {A B C : Tab} {i j : Nat} {f g : Nat → Nat}
theorem cell_val (h : i < A.length) : cell A i = A[i] := by
  simp [cell, h]
theorem cell_mem (h : i < A.length) : cell A i ∈ A := by
  rw [cell_val h]; exact List.getElem_mem h
theorem mem_cell {a : Row} (h : a ∈ A) : ∃ i, i < A.length ∧ cell A i = a := by
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,(cell_val hi).trans ei⟩
theorem cell_left (B : Tab) (h : i < A.length) :
    cell (A ++ B) i = cell A i := by simp [cell,List.getElem?_append_left h]
theorem cell_right (A B : Tab) (i : Nat) :
    cell (A ++ B) (A.length + i) = cell B i := by
  simp [cell,List.getElem?_append_right]
theorem cell_take (h : i < j) : cell (A.take j) i = cell A i := by
  simp [cell,h]
@[simp] theorem glue_length (A B f) : (glue B A f).length = B.length + A.length := by
  simp [glue]
@[simp] theorem put_length (A k) : (put k A).length = A.length + 1 := by simp [put]
@[simp] theorem grow_length (A k j) : (grow k A j).length = A.length+j := by
  induction j with
  | zero => rfl
  | succ j ih => simp only [grow,put_length,ih,Nat.add_assoc]
theorem cell_glue (A : Tab) (f) (hi : i < B.length) :
    cell (glue B A f) i = cell B i := cell_left _ hi
theorem cell_copy (B : Tab) (g) (hi : i < A.length) :
    cell (glue B A g) (B.length+i) = (cell A i).shift g := by
  rw [glue,cell_right]; simp [cell,hi]
theorem cell_put (k) (hi : i < A.length) : cell (put k A) i = cell A i :=
  cell_left _ hi
@[simp] theorem cell_new (k A) : cell (put k A) A.length = Row.mk k A id := by
  simp [put,cell]

@[simp] theorem shift_k (r g) : (Row.shift g r).k = r.k := rfl
@[simp] theorem shift_src (r g) : (Row.shift g r).src = r.src := rfl
@[simp] theorem shift_f (r g) : (Row.shift g r).f = g ∘ r.f := rfl
@[simp] theorem shift_id (r) : Row.shift id r = r := Row.eta r
@[simp] theorem shift_twice (r f g) :
    Row.shift g (Row.shift f r) = Row.shift (g ∘ f) r := rfl

/-- No chronological log is needed. The restriction of a row's function
    to the positions at or below its level serves as its history. -/
structure Maps (B A : Tab) (f : Nat → Nat) : Prop where
  into : ∀ {i}, i < B.length → f i < A.length
  inj : ∀ {i j}, i < B.length → j < B.length → f i = f j → i = j
  lvl : ∀ {i}, i < B.length → level A (f i) = level B i
  base : ∀ {i}, i < B.length → (cell A (f i)).src = (cell B i).src
  hist : ∀ {i j}, i < B.length → j < (cell B i).src.length →
    level (cell B i).src j ≤ level B i →
    (cell A (f i)).f j = f ((cell B i).f j)

theorem Maps.refl (A : Tab) : Maps A A id :=
  ⟨fun hi => hi, fun _ _ e => e, fun _ => rfl, fun _ => rfl, fun _ _ _ => rfl⟩

theorem Maps.comp (hg : Maps B C g) (hf : Maps A B f) : Maps A C (g ∘ f) where
  into hi := hg.into (hf.into hi)
  inj hi hj e := hf.inj hi hj (hg.inj (hf.into hi) (hf.into hj) e)
  lvl hi := (hg.lvl (hf.into hi)).trans (hf.lvl hi)
  base hi := (hg.base (hf.into hi)).trans (hf.base hi)
  hist hi hj l := by
    simp only [Function.comp_apply]
    rw [hg.hist (hf.into hi), hf.hist hi hj l]
    · rw [hf.base hi]; exact hj
    · rw [hf.base hi,hf.lvl hi]; exact l

theorem Maps.left (A B : Tab) : Maps A (A ++ B) id where
  into hi := by simp only [id,List.length_append]; omega
  inj _ _ h := h
  lvl hi := by simp only [level,id,cell_left B hi]
  base hi := by rw [id,cell_left B hi]
  hist hi _ _ := by rw [id,cell_left B hi]; rfl

structure Fits (A : Tab) (i : Nat) : Prop where
  shorter : (cell A i).src.length ≤ i
  maps : Maps (cell A i).src A (cell A i).f
  early : ∀ {j}, j < (cell A i).src.length → (cell A i).f j < i
  prior : Home A i → (cell A i).src = A.take i
  fixed : Home A i → (cell A i).f = id

inductive Legal : Tab → Prop where
  | intro {A : Tab} (fits : ∀ {i}, i < A.length → Fits A i)
      (sub : ∀ {i}, i < A.length → Legal (cell A i).src) : Legal A

theorem Legal.fits (a : Legal A) (hi : i < A.length) : Fits A i := by
  cases a with | intro h _ => exact h hi
theorem Legal.sub (a : Legal A) (hi : i < A.length) : Legal (cell A i).src := by
  cases a with | intro _ h => exact h hi
theorem Legal.empty : Legal [] := by
  constructor <;> intro i h <;> cases h

theorem Fits.left (hi : i < A.length) (m : Fits A i) (B : Tab) : Fits (A++B) i := by
  have he := cell_left B hi
  have e : Home (A++B) i → Home A i := by simp [Home,he]
  refine ⟨by rw [he]; exact m.shorter, ?_, ?_, ?_, ?_⟩
  · rw [he]; exact (Maps.left A B).comp m.maps
  · rw [he]; exact m.early
  · intro g; rw [he,m.prior (e g),List.take_append_of_le_length (Nat.le_of_lt hi)]
  · intro g; rw [he]; exact m.fixed (e g)

theorem Legal.put (a : Legal A) (k : Nat) : Legal (put k A) := by
  constructor
  · intro i hi
    rw [put_length] at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · constructor
      · simp
      · rw [cell_new]; exact Maps.left _ _
      · simp
      · intro; rw [cell_new, Row.mk_src, BBZ.put, List.take_append_of_le_length (Nat.le_refl _)]; simp
      · intro; simp
    · exact (a.fits lt).left lt _
  · intro i hi
    rw [put_length] at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · simpa using a
    · rw [cell_put k lt]; exact a.sub lt

theorem Legal.grow (a : Legal A) (k j : Nat) : Legal (grow k A j) := by
  induction j with
  | zero => exact a
  | succ j ih => exact ih.put k

end BBZ
