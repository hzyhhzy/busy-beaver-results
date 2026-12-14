import Obligations

/-! Embed the state of a fundamental-sequence calculation in a world
    of the ordinary counter. A proxy retains a snapshot of all earlier
    proxies at its creation. This extra history is used only in proofs. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section

def cost (k : Nat) := 16*(k+1)
theorem cost_pos (k) : 16 ≤ cost k := by unfold cost; omega
theorem cost_inc {i j} (h : i < j) : cost i < cost j := by unfold cost; omega
theorem cost_next (i) : cost (i+1) = cost i + 16 := by unfold cost; omega

inductive Proxy where
  | mk (idx : Nat) (prev : List Proxy)
def Proxy.idx : Proxy → Nat | .mk j _ => j
def Proxy.prev : Proxy → List Proxy | .mk _ l => l
def Proxy.lift (f : Nat → Nat) (x : Proxy) := Proxy.mk (f x.idx) x.prev

@[simp] theorem Proxy.lift_idx (f x) : (Proxy.lift f x).idx = f x.idx := rfl
@[simp] theorem Proxy.lift_prev (f x) : (Proxy.lift f x).prev = x.prev := rfl
@[simp] theorem Proxy.lift_id (x) : Proxy.lift id x = x := by cases x; rfl
theorem Proxy.eq {x y : Proxy} (p : x.idx = y.idx) (e : x.prev = y.prev) : x = y := by
  cases x; cases y; simp only [idx] at p; simp only [prev] at e; rw [p,e]
theorem Proxy.fixed {f : Nat → Nat} {x : Proxy} (h : f x.idx = x.idx) : x.lift f = x :=
  Proxy.eq h rfl
abbrev Plan := Nat → Proxy

variable {q c d m n i j k x : Nat} {A U : Tab} {α β : Plan}
  {W V Z : World (.count q) c} {r : Row} {f : Nat → Nat}

structure Site (W : World (.count q) c) (A : Tab) (α : Plan) (i : Nat) : Prop where
  later : c ≤ (α i).idx
  valid : (α i).idx < W.A.length
  lvl : level W.A (α i).idx = cost (level A i)
  native : Home A i → Home W.A (α i).idx ∧
    ∀ j, j < i → (α j).idx < (α i).idx ∧ (α i).prev[j]? = some (α j)

def Sim (W : World (.count q) c) (A : Tab) (α : Plan) : Prop :=
  Legal A ∧ (∀ i, i < A.length → Site W A α i) ∧
    ∀ (r : Row) (_ : r ∈ A), ∃ (P : World (.count q) c) (β : Plan) (f : Nat → Nat),
      P.x ≤ W.x ∧ Row.mk (cost r.k) P.A f ∈ W.A ∧ Sim P r.src β ∧
      ∀ j, j < r.src.length → α (r.f j) = (β j).lift f
termination_by sizeOf A
decreasing_by
  rename_i hr
  have := List.sizeOf_lt_of_mem hr
  cases r
  simp [Row.src] at *
  omega

def Stored (W : World (.count q) c) (α : Plan) (r : Row) :=
  ∃ (P : World (.count q) c) (β : Plan) (f : Nat → Nat),
    P.x ≤ W.x ∧ Row.mk (cost r.k) P.A f ∈ W.A ∧ Sim P r.src β ∧
    ∀ j, j < r.src.length → α (r.f j) = (β j).lift f

theorem sim_iff : Sim W A α ↔ Legal A ∧ (∀ i, i < A.length → Site W A α i) ∧
    ∀ r ∈ A, Stored W α r := by rw [Sim]; rfl
theorem Sim.legal (s : Sim W A α) : Legal A := (sim_iff.mp s).1
theorem Sim.site (s : Sim W A α) (h : i < A.length) : Site W A α i :=
  (sim_iff.mp s).2.1 i h
theorem Sim.saved (s : Sim W A α) (h : r ∈ A) : Stored W α r :=
  (sim_iff.mp s).2.2 r h
theorem Sim.empty (W : World (.count q) c) : Sim W [] (fun _ => .mk 0 []) :=
  by rw [sim_iff]; exact ⟨.empty,by simp,by simp⟩

theorem Stored.transport (t : Stored W α r) (e : Ext W V d f) {r' : Row}
    (a : r'.src = r.src) (b : r'.k = r.k)
    (eq : ∀ i, i < r.src.length → β (r'.f i) = (α (r.f i)).lift f) : Stored V β r' := by
  obtain ⟨D,γ,u,l,h,p,s⟩ := t
  refine ⟨D,γ,f ∘ u,Nat.le_trans l e.le,?_,?_,?_⟩
  · rw [b]
    exact e.copies _ h
  · rw [a]; exact p
  · rw [a]; intro j hj
    rw [eq j hj,s j hj]; rfl

theorem Site.transfer (a : Site W A α i) (e : Incl W V)
    (b : ∀ j, j ≤ i → α j = β j) (r : cell U i = cell A i) : Site V U β i := by
  have t := (e 0).map
  have u := b i (Nat.le_refl _)
  constructor
  · rw [←u]; exact a.later
  · rw [←u]; exact t.into a.valid
  · rw [←u,show level U i = level A i from congrArg Row.k r]
    exact (t.lvl a.valid).trans a.lvl
  · intro h
    rw [Home,r] at h
    rw [←u]
    obtain ⟨home,old⟩ := a.native h
    refine ⟨(congrArg List.length (t.base a.valid)).trans home,?_⟩
    intro j hj; rw [←b j (Nat.le_of_lt hj)]
    exact old j hj

theorem Sim.incl (a : Sim W A α) (e : Incl W V) : Sim V A α := by
  apply sim_iff.mpr
  refine ⟨a.legal,fun i h => (a.site h).transfer e (fun _ _ => rfl) rfl,?_⟩
  intro r hr
  apply (a.saved hr).transport (e 0) rfl rfl
  intro i hi; rw [Proxy.lift_id]


theorem saved_link (a : Legal A) (hr : r ∈ A) (h : i < r.src.length) :
    r.f i < A.length := by
  obtain ⟨j,hj,rfl⟩ := mem_cell hr
  exact (a.fits hj).maps.into h

theorem Sim.add (a : Sim W A α) (e : Incl W V)
    (eq : V.A = put (cost k) W.A) : ∃ β, Sim V (put k A) β := by
  let value := Proxy.mk W.A.length ((List.range A.length).map α)
  let β : Plan := fun j => if j = A.length then value else α j
  have old (i : Nat) (h : i < A.length) : β i = α i := if_neg (Nat.ne_of_lt h)
  have last : β A.length = value := if_pos rfl
  refine ⟨β,sim_iff.mpr ⟨a.legal.put _,?_,?_⟩⟩
  · intro i hi
    rw [put_length] at hi
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|lt
    · constructor
      · rw [last]; exact W.pub.len
      · rw [last,eq,put_length]; exact Nat.lt_succ_self _
      · rw [last,level,level,eq,cell_new]
        change (cell (put (cost k) W.A) W.A.length).k = _
        rw [cell_new]; rfl
      · intro _
        rw [last]
        refine ⟨?_,?_⟩
        · change Home V.A W.A.length; rw [Home,eq,cell_new]; rfl
        · intro j hj
          rw [old j hj]
          have p := a.site hj
          exact ⟨p.valid,by simp [value,Proxy.prev,hj]⟩
    · exact (a.site lt).transfer e
        (fun j hj => (old j (Nat.lt_of_le_of_lt hj lt)).symm) (cell_put _ lt)
  · intro r hr
    rcases List.mem_append.mp hr with hin|hex
    · apply (a.saved hin).transport (e 0) rfl rfl
      intro i hi; rw [old _ (saved_link a.legal hin hi),Proxy.lift_id]
    · obtain rfl := List.mem_singleton.mp hex
      refine ⟨W,α,id,e.le,?_,a,?_⟩
      · simp [eq,put]
      · intro j hj; exact (old j hj).trans (Proxy.lift_id _).symm

/-- A whole batch of appended rows is simulated by a single descent. -/
theorem Sim.grow (a : Sim W A α) (hk : cost k < W.h) (hi : i < W.x) :
    ∃ (Y : World (.count q) c) (β : Plan),
      Incl W Y ∧ Y.h = cost k ∧ Sim Y (BBZ.grow k A i) β := by
  obtain ⟨X,l,b,_⟩ := W.descend hk
  have t := a.incl l
  have h := Nat.lt_of_lt_of_le hi l.le
  have run (j : Nat) (le : j ≤ i) :
      ∃ (Y : World (.count q) c) (β : Plan), Incl X Y ∧ Y.h = cost k ∧
        Y.A = BBZ.grow (cost k) X.A j ∧ Y.x = X.x ∧ Sim Y (BBZ.grow k A j) β := by
    induction j with
    | zero =>
      obtain ⟨Y,e,g,z,m,_⟩ := X.down b (j:=0) (by omega)
      exact ⟨_,_,e,g,z,m,t.incl e⟩
    | succ j ih =>
      obtain ⟨Y,β,_,_,z,m,s⟩ := ih (by omega)
      obtain ⟨Z,e,g,w,u,_⟩ := X.down b (j:=j+1) (by omega)
      have eq : Z.A = put (cost k) Y.A := by rw [z,w,BBZ.grow]
      have inc : Incl Y Z := Incl.of_add .num (by omega) eq
      obtain ⟨γ,v⟩ := s.add inc eq
      exact ⟨Z,γ,e,g,w,u,v⟩
  obtain ⟨Y,β,t,u,_,_,v⟩ := run i (Nat.le_refl _)
  exact ⟨Y,β,l.trans t,u,v⟩

end
end BBZ.Fast
