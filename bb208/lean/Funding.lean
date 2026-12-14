import Mirrors

/-! Covering one fundamental sequence. The return branch restores the
    height prescribed by its source row. A growth branch drops to a
    strictly lower height. Only eight units are spent in the parent. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section
variable {q c m j k : Nat} {s t : Node} {g : NFun}
    {W V : World (.count q) c} {α : Plan} {A : Tab}

theorem room (x : Nat) : x*x+x < 2^(2^x) ∧ x+x ≤ 2^(2^x) := by
  have h : x+x ≤ 2^x := by
    cases x with
    | zero => decide
    | succ y =>
      rw [Nat.pow_succ,Nat.mul_two]
      exact Nat.add_le_add Nat.lt_two_pow_self Nat.lt_two_pow_self
  refine ⟨?_,Nat.le_trans h (Nat.le_of_lt Nat.lt_two_pow_self)⟩
  rw [←Nat.mul_succ]
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) h)
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le
    (Nat.mul_lt_mul_of_pos_right Nat.lt_two_pow_self (Nat.zero_lt_succ _))
    (Nat.mul_le_mul_left _ Nat.lt_two_pow_self)

def Provides (q c : Nat) (s : Node) : Prop :=
  ∀ (W : World (.count q) c) (α : Plan), Sim W s.tab α → s.tab.length ≤ W.x → cost s.ht ≤ W.h →
      ∃ V, Incl W V ∧ G V s

theorem provideChild (hc : 5 ≤ c) (a : Sim W s.tab α)
    (height : cost s.ht ≤ W.h+8) (rows : s.tab.length+s.tab.length ≤ W.x)
    (growRoom : s.tab.length+m ≤ W.x)
    (want : t ∈ kids s m) (next : Provides q c t) :
    ∃ Y, Reach 5 W Y ∧ G Y t := by
  rcases List.mem_append.mp want with r|h
  · obtain ⟨z,hz,i,ok,rfl⟩ := mem_returns.mp r
    obtain ⟨Z,β,e,k,b⟩ := a.back hz ok
    have lt : z.src.length ≤ s.tab.length := by
      obtain ⟨j,hj,rfl⟩ := mem_cell hz
      exact Nat.le_trans (a.legal.fits hj).shorter (Nat.le_of_lt hj)
    have bound : (retTab s.tab z i).length ≤ Z.x := by
      rw [retTab,glue_length]
      have l := e.le
      omega
    obtain ⟨Y,u,v⟩ := next Z β b bound (Nat.le_of_eq k.symm)
    exact ⟨_,(e.weaken hc).trans (.fromIncl u),v⟩
  · rcases s with ⟨(_|k),A⟩
    · cases h
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp h
    have lt := List.mem_range.mp hj
    change cost (k+1) ≤ W.h+8 at height
    rw [cost_next] at height
    change A.length+m ≤ W.x at growRoom
    obtain ⟨Z,β,e,h,b⟩ := a.grow (k:=k) (i:=j) (by omega) (by omega)
    have bound : (grow k A j).length ≤ Z.x := by
      rw [grow_length]
      have l := e.le
      omega
    obtain ⟨Y,u,v⟩ := next Z β b bound (Nat.le_of_eq h.symm)
    exact ⟨_,.fromIncl (e.trans u),v⟩

theorem provideList (hc : 5 ≤ c) (a : Sim W s.tab α)
    (height : cost s.ht ≤ W.h+5) (len : s.tab.length ≤ W.x)
    (ih : ∀ t, Child t s → Provides q c t) (pg : P W g) (hm : m ≤ W.x) :
    ∃ Y, Incl W Y ∧ P Y (fold (kids s m) g) := by
  have floor := cost_pos s.ht
  obtain ⟨X,p,h,r⟩ := W.raise (by omega)
  obtain ⟨Y,t,u,z⟩ := X.raise (by omega)
  have l := p.trans t
  have e := Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) r) z
  obtain ⟨rm,rl⟩ := room W.x
  have small : (kids s m).length < Y.x := Nat.lt_of_le_of_lt (kids_len a.legal m)
    (Nat.lt_of_le_of_lt (Nat.add_le_add (Nat.mul_le_mul len len) hm)
      (Nat.lt_of_lt_of_le rm e))
  have rowBound := Nat.le_trans rl e
  obtain ⟨k,hk⟩ : ∃ k, Y.h = k+1 := ⟨Y.h-1,by omega⟩
  have ready (V : World (.count q) c) (hv : V.h = k) (inc : Incl Y V)
      (s' : Node) (h' : s' ∈ kids s m) : ∃ Z, Reach 5 V Z ∧ G Z s' := by
    have i := inc.le
    exact provideChild hc (a.incl (l.trans inc)) (by omega) (by omega) (by omega)
      h' (ih s' (isChild h'))
  obtain ⟨V,y,b⟩ := runP hc (pg.incl l) hk _ small ready
  exact ⟨_,l.trans y,b⟩


theorem provides (hc : 5 ≤ c) (ok : Good s) : Provides q c s := by
  induction ok with
  | intro s desc ih =>
    intro W α a len height
    have ok : Good s := .intro _ desc
    have floor := cost_pos s.ht
    obtain ⟨T,i,h,_,b⟩ := W.save (by omega)
    refine ⟨T,i,forceG hc b ?_⟩
    intro V ev lv g pg
    obtain ⟨S,p,r,_,d⟩ := V.save (by omega)
    refine ⟨S,.fromIncl p,forceP (by omega) d ?_⟩
    intro U eu lu A qa
    obtain ⟨D,y,t,_,f⟩ := U.save (by omega)
    refine ⟨D,.fromIncl y,forceQ (by omega) f ?_⟩
    intro Y ey ly n hn
    change A (transform s g n)
    rw [transform_eq ok]
    obtain ⟨L,w,z,big⟩ := Y.raise (by omega)
    have lt : n < L.x := Nat.lt_of_le_of_lt hn
      (Nat.lt_of_lt_of_le Nat.lt_two_pow_self big)
    obtain ⟨k,hk⟩ : ∃ k, L.h = k+1 := ⟨L.h-1,by omega⟩
    apply runQ (by omega) (qa.incl (ly.trans w)) hk lt
    intro M vm em x hx
    have sub := lu.trans (ly.trans (w.trans em))
    have inc := lv.trans sub
    obtain ⟨N,o,f⟩ := provideList hc (a.incl inc) (by omega)
      (Nat.le_trans len inc.le) ih (pg.incl sub) hx
    exact ⟨N,_,.fromIncl o,f,rfl⟩

/-- A linear change of the root height is sufficient. This avoids any
    estimate of the length of a finite-order arithmetic derivation. -/
theorem direct (n : Nat) : limitFunction n < B (cost n + 3) := by
  have z := cost_pos n
  obtain ⟨W,h,x⟩ := initial (cost n+3) (cost n+1) (by omega)
  obtain ⟨S,_,l,_,sv⟩ := W.save (by omega)
  have one := successorP (by omega) (by omega : 4 ≤ S.h) sv
  obtain ⟨Y,e,u⟩ := provides (q:=B (cost n+3)) (c:=cost n+1) (by omega)
    (root_good n) S _ (Sim.empty S) (Nat.zero_le _) (by change cost n ≤ S.h;omega)
  obtain ⟨V,r,p⟩ := u Y (.id _) Nat.succ (one.incl e)
  obtain ⟨U,b,t⟩ := p V (.id _) _ Q.all
  have le : n ≤ U.x := by
    have d := sv.1
    have a := e.le
    have j := r.le
    have g := b.le
    unfold cost at *
    omega
  exact t.now le

end
end BBZ.Fast
