import FiniteProofs

/-! Bounding a provable well-order by a tree. If an element does
    not fit, choose a predecessor that fails at every child. A saved
    row supplies a child wherever a least element is proposed. -/
set_option autoImplicit false
namespace BBZ.OrderProof
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {r : Nat → Nat → Prop} {s : Node} {n₀ c d i j k : Nat}
variable {W U V : World (.order r) c}

theorem fails (h : ¬ FitsBelow r s i) :
    ∃ j, r j i ∧ ∀ y, Child y s → ¬ FitsBelow r y j := by
  classical
  apply Classical.byContradiction
  intro no
  have next (j : Nat) : ∃ y, r j i → Child y s ∧ FitsBelow r y j := by
    by_cases a : r j i
    · by_cases b : ∃ y, Child y s ∧ FitsBelow r y j
      · obtain ⟨y,p⟩ := b
        exact ⟨y,fun _ => p⟩
      · exact False.elim (no ⟨j,a,fun y e f => b ⟨y,e,f⟩⟩)
    · exact ⟨s,fun v => False.elim (a v)⟩
  exact h (.branch (fun j => (next j).choose)
    (fun j a => ((next j).choose_spec a).1)
    (fun j a => ((next j).choose_spec a).2))

theorem expose (V : World (.order r) c) (i w : Nat)
    (fail : ¬ FitsBelow r ⟨V.h,V.A⟩ i) :
    ∃ Z : World (.order r) c, Incl V Z ∧ i ≤ Z.x ∧ w ≤ Z.x ∧ Z.cut i := by
  let Z : World (.order r) c :=
    ⟨V.h,V.A,V.x+i+w,V.legal,V.good,fun j => V.cut j ∨ j = i,
      fun j b => b.elim (V.bound j) (fun e => e.symm ▸ fail), by have := V.pos;omega,V.pub⟩
  have a : Keeps V Z := fun _ h => Or.inl h
  exact ⟨Z,Incl.of_add (U:=[]) a (by dsimp [Z];omega) (List.append_nil _).symm,
    by dsimp [Z];omega,by dsimp [Z];omega,Or.inr rfl⟩

/-- A finite test on a witness, predecessor, candidate. The last
    variable (a set) cannot be mentioned by this numerical test. -/
abbrev Test := Check [n,n,n,pwr n]
def input (i j w : Nat) := assign (assign (assign
  (g:=[pwr n]) (fun x => nomatch x) i) j) w
def rel (a : Test) (j i : Nat) : Prop := ∃ w, a.val (input i j w)

def smaller (a : Test) : ZOmega.Form [n,pwr n] :=
  .ex n (.conj (.mem (.s (.s .z)) .z) (.ex n a.form))
def least (a : Test) : ZOmega.Form [pwr n] :=
  .ex n (.conj (.mem (.s .z) .z) (.neg (smaller a)))
def nonempty : ZOmega.Form [pwr n] := .ex n (.mem (.s .z) .z)
def bad (a : Test) : ZOmega.Form [] :=
  .ex (pwr n) (.conj nonempty (.neg (least a)))
def wo (a : Test) : ZOmega.Form [] := .neg (bad a)

def env (q : Budget) (c : Nat) : Env q c [pwr n] :=
  push (nilEnv q c) (k:=pwr n) none

variable {a : Test} {S T Y : World (.order (rel a)) c}

theorem certificate (i j w : Nat) (ix : i ≤ Y.x) (jx : j ≤ Y.x) (wx : w ≤ Y.x)
    (h : a.val (input i j w)) :
    Sat (raw a) Y (en (en (en (env _ _) i) j) w) := by
  have f : Wf Y (env _ _) := (nil_wf Y).push (k:=pwr n) (v:=none) trivial
  have e := ((f.push (v:=i) (k:=n) ix).push (v:=j) (k:=n) jx).push (v:=w) (k:=n) wx
  apply (check_exact a e).mpr
  change a.val (nums (en (en (en (env _ _) i) j) w))
  rw [num_assign,num_assign,num_assign]
  have emp : nums (env (.order (rel a)) c) = (fun x => nomatch x) := by
    funext v; cases v with | s x => cases x
  rw [emp];exact h

theorem act_env (q c f) : act f (env q c) = env q c := by
  funext _ v
  cases v with
  | z => rfl
  | s i => cases i

def toll (a : Test) := rank (tr (ZOmega.compile (smaller a))) + 1

theorem below_any_minimum (sv : Saved S T k) (hc : toll a < c) :
    Sat (tr (ZOmega.compile (least a))).neg T (env _ _) := by
  intro U f ext pos
  rw [act_env] at pos
  obtain ⟨i,ok,mem,stop⟩ := pos
  change Nat at i
  change i ≤ U.x at ok
  change U.cut i at mem
  obtain ⟨j,⟨w,hw⟩,miss⟩ := fails (U.bound i mem)
  have e : Ext T U (toll a + 1) f := by
    have l : rank (tr (ZOmega.compile (least a))) = toll a := by
      change max 0 (toll a) = toll a
      exact Nat.zero_max _
    rwa [l] at ext
  obtain ⟨V,u,_,_,back,child,_⟩ := sv.recover hc e
  obtain ⟨Z,inc,jx,wx,cut⟩ := expose V j w (miss _ child)
  have ix := Nat.le_trans ok (Nat.le_trans back.le inc.le)
  apply stop Z (id ∘ u) (back.comp (inc (toll a)))
  change Sat _ Z (act (id ∘ u) (en (env (.order (rel a)) c) i))
  have fixed (v) : act v (en (env (.order (rel a)) c) i) =
      en (env (.order (rel a)) c) i := by
    funext _ z
    cases z with
    | z => rfl
    | s z =>
      cases z with
      | z => rfl
      | s x => cases x
  rw [fixed]
  exact ⟨j,jx,cut,w,wx,certificate i j w ix jx wx hw⟩

theorem first_public {k : Nat} (le : c ≤ k) :
    ∀ j, ∀ p, p < j → Home (grow k [] j) p ∧ c ≤ level (grow k [] j) p := by
  intro j
  induction j with
  | zero => intro p h; cases h
  | succ j ih =>
    intro p hp
    rw [grow]
    by_cases l : p < j
    · have b : p < (grow k [] j).length := by simpa using l
      unfold Home level
      rw [cell_put _ b]
      exact ih _ l
    · have e : p = (grow k [] j).length := by simp; omega
      unfold Home level
      rw [e,cell_new]
      exact ⟨rfl,le⟩

theorem start (c h i : Nat) (hc : c ≤ h)
    (fail : ¬ FitsBelow r ⟨h+2,[]⟩ i) :
    ∃ W : World (.order r) c, W.h = h+1 ∧ i ≤ W.x ∧ h ≤ W.x ∧ W.cut i := by
  let X := grow (h+1) [] c
  have p : Public X c := by
    intro v hv
    exact ⟨by simpa [X] using hv, first_public (Nat.le_succ_of_le hc) c v hv⟩
  let W : World (.order r) c := ⟨h+1,X,i+h+2,Legal.empty.grow _ _,
    (root_good (h+2)).inv (.lower c),fun j => j=i,
    by intro j a d; subst j; exact fail (.up (.lower c) d),by omega,p⟩
  exact ⟨W,rfl,by dsimp [W];omega,by dsimp [W];omega,rfl⟩

/-- One fixed tree accommodates the whole order, simultaneously. -/
theorem bound (proof : ZOmega.Proves (wo a)) :
    ∃ h, ∀ i, FitsBelow (rel a) ⟨h,[]⟩ i := by
  have d : Close [(tr (ZOmega.compile (bad a))).neg.neg] :=
    erase (ZOmega.includeProof proof)
  obtain ⟨m,p⟩ := close_refutes d
  let c := m + toll a + 1
  refine ⟨c+2,?_⟩
  intro i
  apply Classical.byContradiction
  intro fail
  obtain ⟨W,w,ix,hx,cut⟩ := start c c i (Nat.le_refl _) fail
  obtain ⟨T,l,k,_,sv⟩ := W.save (by omega)
  have h := l.le
  have t : Sat (tr (ZOmega.compile (bad a))) T (nilEnv _ _) :=
    ⟨none,trivial,⟨i,Nat.le_trans ix h,l.keeps _ cut⟩,below_any_minimum sv (by dsimp [c];omega)⟩
  have dn : Sat (tr (ZOmega.compile (bad a))).neg.neg T (nilEnv _ _) := by
    intro V f e v
    exact v.conflict (t.sub (e.weaken (by rw [rank];omega)))
  have mc : m ≤ c := by dsimp [c];omega
  apply p T _ mc (by omega) (by omega) (nil_wf T)
  exact TrueAll.add (Γ:=[]) (by intro x y; cases y) dn

end
end BBZ.OrderProof
