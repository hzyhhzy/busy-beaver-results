import Estimates

/-! A paired row carries both an index map (only a proof device) and
the actual stamp map. We evaluate their graphs only on the appropriate
domain and at the birth of the row. -/
set_option autoImplicit false
namespace BBZ
noncomputable section

inductive J where
  | mk (k birth : Nat) (src : List J) (p f : Nat → Nat)
abbrev JT := List J

def J.k : J → Nat | .mk k _ _ _ _ => k
def J.birth : J → Nat | .mk _ a _ _ _ => a
def J.src : J → JT | .mk _ _ V _ _ => V
def J.p : J → Nat → Nat | .mk _ _ _ p _ => p
def J.f : J → Nat → Nat | .mk _ _ _ _ f => f
def J.key (r : J) := (r.k, r.birth, r.src)
def J.tag (r : J) := r.f r.birth
def J.anchor (r : J) := r.p r.src.length

def J.proj : J → Row
  | .mk k _ V p _ => .mk k (V.map J.proj) p
def flat (W : JT) : Tab := W.map J.proj
def slot (W : JT) (i : Nat) := W[i]?.getD (.mk 0 0 [] id id)
def Live (W : JT) (i : Nat) : Prop := (slot W i).anchor = i
def J.shift (u v : Nat → Nat) (r : J) : J :=
  .mk r.k r.birth r.src (u ∘ r.p) (v ∘ r.f)
def joinJ (V W : JT) (u v) := V ++ W.map (J.shift u v)
def addJ (W : JT) (m k : Nat) : JT := W ++ [.mk k m W id id]

@[simp] theorem J.proj_k (r : J) : r.proj.k = r.k := by cases r; rw [J.proj]; rfl
@[simp] theorem J.proj_src (r : J) : r.proj.src = flat r.src := by cases r; rw [J.proj]; rfl
@[simp] theorem J.proj_f (r : J) : r.proj.f = r.p := by cases r; rw [J.proj]; rfl
@[simp] theorem J.proj_shift (u v) (r : J) :
    (r.shift u v).proj = r.proj.shift u := by cases r; simp only [J.shift,J.proj]; rfl
@[simp] theorem J.shift_key (u v) (r : J) : (r.shift u v).key = r.key := rfl
@[simp] theorem J.shift_src (u v) (r : J) : (r.shift u v).src = r.src := rfl
@[simp] theorem J.shift_tag (u v) (r : J) : (r.shift u v).tag = v r.tag := rfl
@[simp] theorem J.shift_anchor (u v) (r : J) : (r.shift u v).anchor = u r.anchor := rfl

@[simp] theorem flat_length (W) : (flat W).length = W.length := List.length_map _
@[simp] theorem flat_nil : flat [] = [] := rfl
@[simp] theorem flat_addJ (W m k) : flat (addJ W m k) = put k (flat W) := by
  simp [flat,addJ,put,J.proj]
@[simp] theorem flat_joinJ (V W u v) :
    flat (joinJ V W u v) = glue (flat V) (flat W) u := by
  simp [flat,joinJ,glue,Function.comp_def]
@[simp] theorem addJ_length (W m k) : (addJ W m k).length = W.length + 1 := by
  simp [addJ]
@[simp] theorem joinJ_length (V W u v) :
    (joinJ V W u v).length = V.length + W.length := by simp [joinJ]

variable {V W U : JT} {i j x y : Nat} {r s : J} {p f u v : Nat → Nat}

theorem of_key (e : r.key = s.key) : r.k = s.k ∧ r.birth = s.birth ∧ r.src = s.src := by
  simpa [J.key] using e
theorem slot_val (h : i < W.length) : slot W i = W[i] := by simp [slot,h]
theorem slot_mem (h : i < W.length) : slot W i ∈ W := by
  rw [slot_val h]; exact List.getElem_mem h
theorem mem_slot (h : r ∈ W) : ∃ i, i < W.length ∧ slot W i = r := by
  obtain ⟨i,hi,ei⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,hi,(slot_val hi).trans ei⟩
theorem mem_flat (hr : r ∈ W) : r.proj ∈ flat W := List.mem_map_of_mem hr
@[simp] theorem cell_flat (W i) : cell (flat W) i = (slot W i).proj := by
  simp only [cell,flat,slot,List.getElem?_map]
  cases W[i]? <;> simp [J.proj]
@[simp] theorem home_flat (W i) : Home (flat W) i ↔ (slot W i).src.length = i := by
  simp [Home]
@[simp] theorem level_flat (W i) : level (flat W) i = (slot W i).k := by simp [level]

theorem slot_left (V : JT) (hi : i < W.length) :
    slot (W ++ V) i = slot W i := by simp [slot,List.getElem?_append_left hi]
theorem live_left (V : JT) (hi : i < W.length) :
    Live (W ++ V) i ↔ Live W i := by rw [Live,slot_left V hi]; rfl
theorem slot_take (h : i < j) : slot (W.take j) i = slot W i := by simp [slot,h]
theorem slot_join (W u v) (hi : i < V.length) :
    slot (joinJ V W u v) i = slot V i := slot_left _ hi
theorem live_join (W u v) (hi : i < V.length) :
    Live (joinJ V W u v) i ↔ Live V i := live_left _ hi
theorem slot_shift (V u v) (hi : i < W.length) :
    slot (joinJ V W u v) (V.length+i) = (slot W i).shift u v := by
  simp [joinJ,slot,hi]
@[simp] theorem slot_new (W k m) :
    slot (addJ W m k) W.length = .mk k m W id id := by simp [addJ,slot]

structure Link (V W : JT) (p f : Nat → Nat) : Prop where
  into : ∀ {x}, x < V.length → p x < W.length
  key : ∀ {x}, x < V.length → (slot W (p x)).key = (slot V x).key
  live : ∀ {x}, x < V.length → (Live W (p x) ↔ Live V x)
  tag : ∀ {x}, x < V.length → Live V x → (slot W (p x)).tag = f (slot V x).tag

theorem Link.left (V W : JT) : Link V (V ++ W) id id where
  into hi := by simp only [id,List.length_append]; omega
  key hi := by rw [id,slot_left W hi]
  live hi := live_left W hi
  tag hi _ := by rw [id,slot_left W hi]; rfl

theorem Link.comp (b : Link V W u v) (a : Link U V p f) :
    Link U W (u ∘ p) (v ∘ f) where
  into hi := b.into (a.into hi)
  key hi := (b.key (a.into hi)).trans (a.key hi)
  live hi := (b.live (a.into hi)).trans (a.live hi)
  tag hi l := (b.tag (a.into hi) ((a.live hi).mpr l)).trans (congrArg v (a.tag hi l))


/-- The position map at the birth index is the index of a representative.
    Only this evaluation uses the position map beyond the source. -/
structure Marked (W : JT) (i m : Nat) : Prop where
  born : 2 ≤ (slot W i).birth
  bound : (slot W i).tag < m
  link : Link (slot W i).src W (slot W i).p (slot W i).f
  past : (slot W i).anchor ≤ i
  kept : Live W (slot W i).anchor
  same : (slot W (slot W i).anchor).key = (slot W i).key
  echo : (slot W (slot W i).anchor).tag = (slot W i).tag
  low : Live W i → (slot W i).birth ≤ (slot W i).tag
  home : Live W i → (slot W i).tag = (slot W i).birth → (slot W i).src.length = i
  orig : (slot W i).src.length = i →
    Live W i ∧ (slot W i).src = W.take i ∧ (slot W i).tag = (slot W i).birth

def SortedJ (W : JT) := ∀ {i j}, i < j → j < W.length → Live W i → Live W j →
  (slot W i).tag < (slot W j).tag

inductive Aligned (m : Nat) : JT → Prop where
  | intro {W : JT} (legal : Legal (flat W)) (sorted : SortedJ W)
      (mark : ∀ {i}, i < W.length → Marked W i m)
      (sub : ∀ {i}, i < W.length → Aligned m (slot W i).src) : Aligned m W

variable {m n : Nat}
theorem Marked.weaken (a : Marked W i m) (le : m ≤ n) : Marked W i n :=
  { a with bound := Nat.lt_of_lt_of_le a.bound le }

theorem Marked.left (a : Marked W i m) (hi : i < W.length) (V) :
    Marked (W++V) i m := by
  have l := Nat.lt_of_le_of_lt a.past hi
  have e := slot_left V hi
  constructor
  · rw [e]; exact a.born
  · rw [e]; exact a.bound
  · rw [e]; exact (Link.left W V).comp a.link
  · rw [e]; exact a.past
  · rw [e]; exact (live_left V l).mpr a.kept
  · rw [e,slot_left V l]; exact a.same
  · rw [e,slot_left V l]; exact a.echo
  · rw [e,live_left V hi]; exact a.low
  · rw [e,live_left V hi]; exact a.home
  · rw [e,live_left V hi,List.take_append_of_le_length (Nat.le_of_lt hi)]; exact a.orig

namespace Aligned
theorem legal (a : Aligned m W) : Legal (flat W) := by cases a; assumption
theorem sorted (a : Aligned m W) : SortedJ W := by cases a; assumption
theorem mark (a : Aligned m W) (hi : i < W.length) : Marked W i m := by
  cases a with | intro _ _ A _ => exact A hi
theorem sub (a : Aligned m W) (hi : i < W.length) : Aligned m (slot W i).src := by
  cases a with | intro _ _ _ A => exact A hi

theorem weaken (a : Aligned m W) (le : m ≤ n) : Aligned n W := by
  induction a with
  | intro h s b _ ih => exact .intro h s (fun hi => (b hi).weaken le) (fun hi => ih hi)

theorem nil (m) : Aligned m [] := by
  refine .intro Legal.empty ?_ ?_ ?_
  · intro i j _ h; cases h
  all_goals intro i h; cases h

theorem from_row (a : Aligned m W) (hr : r ∈ W) :
    Link r.src W r.p r.f ∧ Aligned m r.src := by
  obtain ⟨i,h,rfl⟩ := mem_slot hr
  exact ⟨(a.mark h).link,a.sub h⟩

theorem unique (a : Aligned m W) (hi : i < W.length) (hj : j < W.length)
    (li : Live W i) (lj : Live W j) (e : (slot W i).tag = (slot W j).tag) : i = j := by
  rcases Nat.lt_trichotomy i j with lt|eq|gt
  · exact False.elim (Nat.ne_of_lt (a.sorted lt hj li lj) e)
  · exact eq
  · exact False.elim (Nat.ne_of_lt (a.sorted gt hi lj li) e.symm)

theorem add (a : Aligned m W) (lo : 2 ≤ m) (lt : m < n) (k) :
    Aligned n (addJ W m k) := by
  have b := a.weaken (Nat.le_of_lt lt)
  have cut (j) (h : j < (addJ W m k).length) : j = W.length ∨ j < W.length := by
    rw [addJ_length] at h; omega
  refine .intro (by rw [flat_addJ]; exact a.legal.put _) ?_ ?_ ?_
  · intro i j e h l r
    rcases cut j h with rfl|hj
    · rw [slot_new, show slot (addJ W m k) i = slot W i from slot_left _ e]
      exact (a.mark e).bound
    · have hi := Nat.lt_trans e hj
      unfold addJ at l r ⊢
      rw [slot_left _ hi,slot_left _ hj]
      exact a.sorted e hj ((live_left _ hi).mp l) ((live_left _ hj).mp r)
  · intro i h
    rcases cut i h with rfl|hi
    · have l : Live (addJ W m k) W.length := by rw [Live,slot_new]; rfl
      constructor
      · rw [slot_new]; exact lo
      · rw [slot_new]; exact lt
      · rw [slot_new]; exact Link.left _ _
      · rw [slot_new]; exact Nat.le_refl _
      · rw [slot_new]; exact l
      · rw [slot_new]; change (slot (addJ W m k) W.length).key = _; rw [slot_new]
      · rw [slot_new]; change (slot (addJ W m k) W.length).tag = _; rw [slot_new]
      · rw [slot_new]; exact fun _ => Nat.le_refl _
      · rw [slot_new]; exact fun _ _ => rfl
      · rw [slot_new]
        refine fun _ => ⟨l,?_,rfl⟩
        rw [addJ,List.take_append_of_le_length (Nat.le_refl _)]; simp [J.src]
    · exact (b.mark hi).left hi _
  · intro i h
    rcases cut i h with rfl|hi
    · rw [slot_new]; exact b
    · rw [addJ,slot_left _ hi]; exact b.sub hi
end Aligned

end
end BBZ
