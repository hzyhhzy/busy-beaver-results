import Joint

/-! Repetitions of a label may activate extra pairs in the accelerated
program. They never introduce a return outside the accessible tree. -/
set_option autoImplicit false
namespace BBZ
noncomputable section

def Fires (r t : J) := r.f t.birth ≤ t.birth ∧ t.tag ≤ t.birth
instance (r t) : Decidable (Fires r t) := by unfold Fires; infer_instance
def Finds (r t : J) (x : Nat) (q : J) := r.f q.tag = x ∧ q.k < t.k
instance (r t x q) : Decidable (Finds r t x q) := by unfold Finds; infer_instance

def probe (r t : J) (x : Nat) (a : Nat) (q : J) :=
  if Finds r t x q then q.tag else a
def transport (r t : J) (m x : Nat) :=
  if x < t.birth then x else r.src.foldl (probe r t x) (x^m)
def pos (r t : J) := move (flat r.src) r.p t.src.length
def copyJ (W : JT) (r t : J) (m : Nat) :=
  joinJ r.src W (pos r t) (transport r t m)

variable {V W : JT} {i j x y m : Nat} {r t : J}

theorem probe_none (no : ∀ q ∈ V, ¬Finds r t x q) (a) :
    V.foldl (probe r t x) a = a := by
  induction V generalizing a with
  | nil => rfl
  | cons q V ih =>
    rw [List.foldl_cons,ih (fun y h => no y (.tail _ h)),probe,if_neg (no q (.head _))]

theorem probe_stays (un : ∀ q ∈ V, Finds r t x q → q.tag = y) :
    V.foldl (probe r t x) y = y := by
  induction V with
  | nil => rfl
  | cons q V ih =>
    have e : probe r t x y q = y := by
      rw [probe]; split
      · exact un q (.head _) (by assumption)
      · rfl
    rw [List.foldl_cons,e,ih (fun z h => un z (.tail _ h))]

theorem probe_some (un : ∀ q ∈ V, Finds r t x q → q.tag = y)
    (ok : ∃ q ∈ V, Finds r t x q) (a) : V.foldl (probe r t x) a = y := by
  induction V generalizing a with
  | nil => simp at ok
  | cons q V ih =>
    have h := fun z hz => un z (.tail q hz)
    rw [List.foldl_cons]
    by_cases k : Finds r t x q
    · rw [probe,if_pos k,un q (.head _) k,probe_stays h]
    · obtain ⟨z,hz,l⟩ := ok
      rcases List.mem_cons.mp hz with rfl|hz
      · exact (k l).elim
      · exact ih h ⟨z,hz,l⟩ _

theorem Aligned.rep (a : Aligned m W) (hr : r ∈ W) :
    r.anchor < W.length ∧ Live W r.anchor ∧
      (slot W r.anchor).key = r.key ∧ (slot W r.anchor).tag = r.tag := by
  obtain ⟨i,h,rfl⟩ := mem_slot hr
  have z := a.mark h
  exact ⟨Nat.lt_of_le_of_lt z.past h,z.kept,z.same,z.echo⟩

theorem Aligned.stays (a : Aligned m W) (ht : t ∈ W) (ok : t.tag ≤ t.birth) :
    t.src.length < W.length ∧ (slot W t.src.length).key = t.key ∧
      (slot W t.src.length).tag = t.birth ∧ Live W t.src.length := by
  obtain ⟨l,e,h,b⟩ := a.rep ht
  obtain ⟨_,hb,hs⟩ := of_key h
  have z := a.mark l
  have eq := Nat.le_antisymm (by rw [b,hb]; exact ok) (z.low e)
  have p : t.src.length = t.anchor := (congrArg List.length hs.symm).trans (z.home e eq)
  rw [p]
  exact ⟨l,h,eq.trans hb,e⟩

structure Pairing (m : Nat) (W : JT) (r t : J) : Prop where
  aligned : Aligned m W
  row : r ∈ W
  sub : t ∈ r.src
  fires : Fires r t

namespace Pairing
variable (a : Pairing m W r t)
include a

theorem source : Aligned m r.src := (a.aligned.from_row a.row).2
theorem link : Link r.src W r.p r.f := (a.aligned.from_row a.row).1
theorem small : t.src.length < r.src.length := (a.source.stays a.sub a.fires.2).1
theorem key : (slot r.src t.src.length).key = t.key :=
  (a.source.stays a.sub a.fires.2).2.1
theorem stamp : (slot r.src t.src.length).tag = t.birth :=
  (a.source.stays a.sub a.fires.2).2.2.1
theorem live : Live r.src t.src.length := (a.source.stays a.sub a.fires.2).2.2.2
theorem fixed : r.p t.src.length = t.src.length := by
  have h := (a.link.key a.small).trans a.key
  have l := (a.link.live a.small).mpr a.live
  have e := a.link.tag a.small a.live
  rw [a.stamp] at e
  have z := a.aligned.mark (a.link.into a.small)
  exact (z.home l (Nat.le_antisymm (by
    rw [e,(of_key h).2.1]; exact a.fires.1)
    (z.low l))).symm.trans (congrArg List.length (of_key h).2.2)

theorem passes : Passes r.proj t.src.length := by
  simp only [Passes,J.proj_src,flat_length,home_flat,J.proj_f]
  exact ⟨a.small,congrArg List.length (of_key a.key).2.2,a.fixed⟩
theorem gate : Gate (flat W) (flat r.src) r.p t.src.length := by
  obtain ⟨x,y,z⟩ := a.passes
  simpa using a.aligned.legal.gate (mem_flat a.row) x y z
theorem right : t.src.length < W.length := by simpa using a.gate.leftBound
theorem outerLive : Live W t.src.length := a.fixed ▸ (a.link.live a.small).mpr a.live
theorem outerKey : (slot W t.src.length).key = t.key := by
  simpa only [a.fixed] using (a.link.key a.small).trans a.key

theorem outerTag : (slot W t.src.length).tag = t.birth := by
  have h := (of_key a.outerKey).2
  exact ((a.aligned.mark a.right).orig (congrArg List.length h.2)).2.2.trans h.1

theorem same : W.take t.src.length = r.src.take t.src.length := by
  have h := (of_key a.outerKey).2.2
  have e := (of_key a.key).2.2
  rw [←((a.aligned.mark a.right).orig (congrArg List.length h)).2.1,
      ←((a.source.mark a.small).orig (congrArg List.length e)).2.1,h,e]
theorem prefixEq (lt : x < t.src.length) : slot W x = slot r.src x := by
  rw [←slot_take lt,a.same,slot_take lt]

theorem sameCut (hx : x < W.length) (lx : Live W x) :
    (slot W x).tag < t.birth ↔ x < t.src.length := by
  rw [←a.outerTag]
  constructor
  · intro h
    rcases Nat.lt_trichotomy x t.src.length with gt|eq|lt
    · exact gt
    · exact False.elim ((Nat.ne_of_lt h) (congrArg (fun i => (slot W i).tag) eq))
    · exact False.elim ((Nat.not_lt_of_le (Nat.le_of_lt
        (a.aligned.sorted lt hx a.outerLive lx))) h)
  · intro l; exact a.aligned.sorted l a.right lx a.outerLive

omit a in
theorem position (W : JT) (r t : J) (m) :
    flat (copyJ W r t m) = retTab (flat W) r.proj t.src.length := by
  simp [copyJ,retTab,pos]
end Pairing

theorem eligible_fires (a : Aligned m W) (hr : r ∈ W)
    (p : Passes r.proj i) :
    Fires r (slot r.src i) ∧ (slot r.src i).src.length = i := by
  simp only [Passes,J.proj_src,flat_length,home_flat,J.proj_f] at p
  obtain ⟨li,h,e⟩ := p
  obtain ⟨b,c⟩ := a.from_row hr
  obtain ⟨l,_,f⟩ := (c.mark li).orig h
  have t := b.tag li l
  have k := of_key (b.key li)
  have m := a.mark (b.into li)
  have g := (m.orig ((congrArg List.length k.2.2).trans (h.trans e.symm))).2.2
  rw [f,g,k.2.1] at t
  exact ⟨⟨Nat.le_of_eq t.symm,Nat.le_of_eq f⟩,h⟩

end
end BBZ
