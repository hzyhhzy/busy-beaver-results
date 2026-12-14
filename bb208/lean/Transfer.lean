import Guards

/-! Inverse lookup on stamps implements inverse lookup on positions.
    This includes the repeated and the missing-key cases. -/
set_option autoImplicit false
namespace BBZ
noncomputable section

variable {m i j x y : Nat} {V W : JT} {r t q : J}
namespace Pairing
variable (a : Pairing m W r t)
include a

theorem lower (h : Low (flat r.src) t.src.length j) :
    j < r.src.length ∧ (slot r.src j).k < t.k := by
  simpa only [Low,flat_length,level_flat,(of_key a.key).1] using h

theorem reflects (hx : x < W.length) (lx : Live W x)
    (hq : q ∈ r.src) (f : Finds r t (slot W x).tag q) :
    Low (flat r.src) t.src.length q.anchor ∧ r.p q.anchor = x := by
  obtain ⟨hy,ly,k,e⟩ := a.source.rep hq
  constructor
  · simp only [Low,flat_length,level_flat,(of_key a.key).1,(of_key k).1]
    exact ⟨hy,f.2⟩
  · apply a.aligned.unique (a.link.into hy) hx ((a.link.live hy).mpr ly) lx
    rw [a.link.tag hy ly,e]; exact f.1

theorem hits (hx : x < W.length) (lx : Live W x) (cut : t.birth ≤ (slot W x).tag)
    (lo : Low (flat r.src) t.src.length y) (e : r.p y = x) :
    transport r t m (slot W x).tag = (slot r.src y).tag := by
  have hy := (a.lower lo).1
  have ly : Live r.src y := (a.link.live hy).mp (e.symm ▸ lx)
  rw [transport,if_neg (Nat.not_lt_of_le cut)]
  apply probe_some
  · intro z hz f
    have c := a.reflects hx lx hz f
    have eq := a.gate.maps.inj c.1.1 lo.1 (c.2.trans e.symm)
    rw [←eq]; exact (a.source.rep hz).2.2.2.symm
  · refine ⟨_,slot_mem hy,?_,(a.lower lo).2⟩
    rw [←a.link.tag hy ly,e]

theorem misses (hx : x < W.length) (lx : Live W x) (e : t.src.length ≤ x)
    (no : ¬Hit (flat r.src) r.p t.src.length x) :
    transport r t m (slot W x).tag = (slot W x).tag^m := by
  have cut : ¬ (slot W x).tag < t.birth :=
    fun h => Nat.not_lt_of_le e ((a.sameCut hx lx).mp h)
  rw [transport,if_neg cut]
  apply probe_none
  exact fun q hq f => no ⟨_,a.reflects hx lx hq f⟩

theorem into (hx : x < W.length) : pos r t x < (copyJ W r t m).length := by
  simpa only [pos,copyJ,joinJ_length,glue_length,flat_length] using
    (a.gate.back (x:=x) (by simpa)).1

theorem past (hx : x < W.length) : pos r t x ≤ r.src.length + x := by
  simpa only [pos,flat_length] using (a.gate.back (x:=x) (by simpa)).2.1

theorem positionCases (x) :
    (x < t.src.length ∧ pos r t x = x) ∨
    (∃ j, Low (flat r.src) t.src.length j ∧ r.p j = x ∧ pos r t x = j) ∨
    (t.src.length ≤ x ∧ ¬Hit (flat r.src) r.p t.src.length x ∧
       pos r t x = r.src.length + x) := by
  simpa only [pos,flat_length] using a.gate.casesOf x

theorem moveKey (hx : x < W.length) :
    (slot (copyJ W r t m) (pos r t x)).key = (slot W x).key := by
  unfold copyJ
  rcases a.positionCases x with ⟨lt,e⟩|⟨j,l,rfl,e⟩|⟨_,_,e⟩
  · rw [e,slot_join _ _ _ (Nat.lt_trans lt a.small),a.prefixEq lt]
  · rw [e,slot_join _ _ _ (a.lower l).1]; exact (a.link.key (a.lower l).1).symm
  · rw [e,slot_shift _ _ _ hx,J.shift_key]

theorem moveLive (hx : x < W.length) :
    Live (copyJ W r t m) (pos r t x) ↔ Live W x := by
  unfold copyJ
  rcases a.positionCases x with ⟨lt,e⟩|⟨j,l,rfl,e⟩|⟨_,_,e⟩
  · rw [e,live_join _ _ _ (Nat.lt_trans lt a.small)]
    simp only [Live,a.prefixEq lt]
  · rw [e,live_join _ _ _ (a.lower l).1]; exact (a.link.live (a.lower l).1).symm
  · rw [e,Live,slot_shift _ _ _ hx,J.shift_anchor,←e]
    have h := Nat.lt_of_le_of_lt (a.aligned.mark hx).past hx
    exact ⟨fun b => a.gate.moveInj (by rwa [flat_length]) (by rwa [flat_length]) b,
      fun l => congrArg (pos r t) l⟩

theorem moveTag (hx : x < W.length) (lx : Live W x) :
    (slot (copyJ W r t m) (pos r t x)).tag = transport r t m (slot W x).tag := by
  unfold copyJ
  by_cases h : x < t.src.length
  · have e : pos r t x = x := if_pos h
    rw [e,slot_join _ _ _ (Nat.lt_trans h a.small),transport,if_pos ((a.sameCut hx lx).mpr h),
        a.prefixEq h]
  have cut : t.birth ≤ (slot W x).tag := Nat.le_of_not_lt (fun e => h ((a.sameCut hx lx).mp e))
  rcases a.positionCases x with ⟨lt,_⟩|⟨j,l,p,e⟩|⟨_,_,e⟩
  · exact (h lt).elim
  · rw [e,slot_join _ _ _ (a.lower l).1,a.hits hx lx cut l p]
  · rw [e,slot_shift _ _ _ hx,J.shift_tag]

theorem moves : Link W (copyJ W r t m) (pos r t) (transport r t m) :=
  ⟨a.into,a.moveKey,a.moveLive,a.moveTag⟩

theorem newLive (hx : x < W.length) (l : Live (copyJ W r t m) (r.src.length+x)) :
    Live W x ∧ (slot (copyJ W r t m) (r.src.length+x)).tag = (slot W x).tag^m := by
  rw [Live,copyJ,slot_shift _ _ _ hx,J.shift_anchor] at l
  have h := (a.aligned.mark hx).past
  rcases a.positionCases (slot W x).anchor with ⟨lt,e⟩|⟨j,lw,_,e⟩|⟨cut,no,e⟩
  · have := a.small; omega
  · have := (a.lower lw).1; omega
  · have lx : (slot W x).anchor = x := by omega
    rw [lx] at cut no
    rw [copyJ,slot_shift _ _ _ hx,J.shift_tag]
    exact ⟨lx,a.misses hx lx cut no⟩

end Pairing
end
end BBZ
