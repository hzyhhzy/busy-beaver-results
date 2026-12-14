import Proxies

/-! Lifting a return to the bigger table. In particular, position maps
    into the saved prefix are not assumed to be identity on all rows.
    The snapshot handles the prefix, the level ordering handles all the
    other identified positions, and the remaining positions are copies. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section
variable {q c i j k d : Nat} {A U : Tab} {α β : Plan}
  {W V Z : World (.count q) c} {r : Row} {f u v : Nat → Nat}

theorem reflect_site (a : Sim W A α) (b : Sim V U β) (g : Gate A U f i)
    (m : Maps V.A W.A v) (e : α (f i) = (β i).lift v) :
    v (β i).idx = (β i).idx ∧ ∀ j, j < i → α j = β j := by
  obtain ⟨wx,wj⟩ := (a.site g.leftBound).native g.nativeOut
  obtain ⟨vx,vj⟩ := (b.site g.lt).native g.native
  rw [g.fixed] at e
  have idx : (α i).idx = v (β i).idx := congrArg Proxy.idx e
  have prev : (α i).prev = (β i).prev := (congrArg Proxy.prev e).trans rfl
  constructor
  · rw [Home,idx] at wx
    exact wx.symm.trans ((congrArg List.length (m.base (b.site g.lt).valid)).trans vx)
  · intro j hj
    have p := (wj j hj).2
    rw [prev,(vj j hj).2] at p
    exact (Option.some.inj p).symm

theorem staysAbove (e : Ext W Z d u) (bound : c ≤ d) (x : Nat)
    (lo : c ≤ x) (hi : x < W.A.length) : c ≤ u x := by
  apply Nat.le_of_not_lt; intro h
  have y := W.pub h
  have eq : u x = x := e.map.inj y.1 hi (e.fixes (Nat.lt_of_lt_of_le h bound))
  omega

def joined (U : Tab) (α β : Plan) (u : Nat → Nat) : Plan :=
  fun x => if x < U.length then β x else (α (x-U.length)).lift u

theorem joined_left (lt : j < U.length) : joined U α β u j = β j := if_pos lt
theorem joined_right (U α β u j) :
    joined U α β u (U.length+j) = (α j).lift u := by
  simp [joined]; omega

theorem commutes (b : Sim V U β) (g : Gate A U f i)
    (old : ∀ j, j < i → α j = β j)
    (maps : ∀ j, j < U.length → α (f j) = (β j).lift v)
    (e : Ext W Z (β i).idx u)
    (inv : ∀ ⦃x⦄, x < V.A.length → level V.A x < level V.A (β i).idx → u (v x) = x)
    (x : Nat) :
    joined U α β u (move U f i x) = (α x).lift u := by
  rcases g.casesOf x with ⟨l,d⟩|⟨j,h,rfl,d⟩|⟨_,_,d⟩
  · have p := ((b.site g.lt).native g.native).2 x l
    rw [d,joined_left (Nat.lt_trans l g.lt),old x l,Proxy.fixed (e.fixes p.1)]
  · have lt : level V.A (β j).idx < level V.A (β i).idx := by
      rw [(b.site h.1).lvl,(b.site g.lt).lvl]
      exact cost_inc h.2
    rw [d,joined_left h.1,maps j h.1]
    apply Proxy.eq
    · exact (inv (b.site h.1).valid lt).symm
    · rfl
  · rw [d,joined_right]

theorem joinSim (a : Sim W A α) (b : Sim V U β) (g : Gate A U f i)
    (e : Ext W Z (β i).idx u) (inc : Incl V Z)
    (eq : ∀ x, joined U α β u (move U f i x) = (α x).lift u) :
    Sim Z (glue U A (move U f i)) (joined U α β u) := by
  refine sim_iff.mpr ⟨g.legal,?_,?_⟩
  · intro x hx
    by_cases l : x < U.length
    · exact (b.site l).transfer inc (fun j h => (joined_left (Nat.lt_of_le_of_lt h l)).symm)
        (cell_glue _ _ l)
    rw [glue_length] at hx
    obtain ⟨j,hj,rfl⟩ : ∃ j, j < A.length ∧ x = U.length+j :=
      ⟨x-U.length,by omega,by omega⟩
    have w := a.site hj
    constructor
    · rw [joined_right,Proxy.lift_idx]
      exact staysAbove e (b.site g.lt).later _ w.later w.valid
    · rw [joined_right,Proxy.lift_idx]
      exact e.map.into w.valid
    · rw [joined_right,Proxy.lift_idx,e.map.lvl w.valid,w.lvl]
      unfold level
      rw [cell_copy _ _ hj,shift_k]
    · exact fun h => (g.fresh hj h).elim
  · intro r hr
    rcases List.mem_append.mp hr with h|h
    · apply (b.saved h).transport (inc 0) rfl rfl
      intro j hj
      rw [Proxy.lift_id]; exact joined_left (saved_link b.legal h hj)
    · obtain ⟨z,hz,rfl⟩ := List.mem_map.mp h
      exact (a.saved hz).transport e rfl rfl (fun j _ => eq (z.f j))

theorem Sim.back (s : Sim W A α) (hr : r ∈ A) (p : Passes r i) :
    ∃ (Z : World (.count q) c) (γ : Plan), Reach c W Z ∧ Z.h = cost r.k ∧
      Sim Z (retTab A r i) γ := by
  obtain ⟨V,β,v,l,row,b,maps⟩ := s.saved hr
  have g := s.legal.gate hr p.1 p.2.1 p.2.2
  have big : Maps V.A W.A v := by
    obtain ⟨j,hj,eq⟩ := mem_cell row
    have a := (W.legal.fits hj).maps
    rw [eq] at a; exact a
  obtain ⟨fixed,old⟩ := reflect_site s b g big (maps _ p.1)
  have h := b.site p.1
  obtain ⟨Z,u,t,inc,e,_,inv⟩ := V.restore W .num l row h.valid (h.native p.2.1).1 fixed
  exact ⟨Z,_,⟨u,e.weaken h.later⟩,t,joinSim s b g e inc (commutes b g old maps e inv)⟩

end
end BBZ.Fast
