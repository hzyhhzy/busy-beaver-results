import Hierarchy
import Worlds

/-! Quantitative simulation. The three predicates below describe
    obligations at a fixed cutoff q. Their extension ranks 1, 3, 5 leave
    one public position each for using a saved hypothesis. -/
set_option autoImplicit false
namespace BBZ.Fast
noncomputable section

variable {q c d k i j m n : Nat} {s : Node}
    {W V X Y Z : World (.count q) c} {g : NFun} {A : Nat → Prop}

def Reach (d : Nat) (W V : World (.count q) c) := ∃ f, Ext W V d f
theorem Reach.fromIncl (l : Incl W V) : Reach d W V := ⟨_,l d⟩
theorem Reach.id (W : World (.count q) c) : Reach d W W := .fromIncl (.refl W)
theorem Reach.le (e : Reach d W V) : W.x ≤ V.x := by
  obtain ⟨_,h⟩ := e; exact h.le
theorem Reach.trans (e : Reach d W V) (f : Reach d V X) : Reach d W X := by
  obtain ⟨_,a⟩ := e; obtain ⟨_,b⟩ := f; exact ⟨_,a.comp b⟩
theorem Reach.weaken (e : Reach d W V) (l : k ≤ d) : Reach k W V := by
  obtain ⟨_,a⟩ := e; exact ⟨_,a.weaken l⟩
theorem Reach.restore (sv : Saved W V k) (hd : d < c) (e : Reach (d+1) V X) :
    ∃ Y, Y.h = k ∧ Incl W Y ∧ Reach d X Y := by
  obtain ⟨_,u⟩ := e
  obtain ⟨Y,f,b,l,m,_,_⟩ := sv.recover hd u
  exact ⟨Y,b,l,_,m⟩

def Q (W : World (.count q) c) (A : Nat → Prop) :=
  ∀ V, Reach 1 W V → ∀ m, m ≤ V.x → A m

def P (W : World (.count q) c) (g : NFun) :=
  ∀ V, Reach 3 W V → ∀ A, Q V A → ∃ X, Reach 2 V X ∧ Q X (A ∘ g)

def G (W : World (.count q) c) (s : Node) :=
  ∀ V, Reach 5 W V → ∀ g, P V g → ∃ X, Reach 4 V X ∧ P X (transform s g)

theorem Q.now (p : Q W A) (h : m ≤ W.x) : A m := p _ (.id _) _ h
theorem Q.extend (p : Q W A) (e : Reach 1 W V) : Q V A :=
  fun Y r => p Y (e.trans r)
theorem P.extend (p : P W g) (e : Reach 3 W V) : P V g :=
  fun Y r => p Y (e.trans r)
theorem G.extend (p : G W s) (e : Reach 5 W V) : G V s :=
  fun Y r => p Y (e.trans r)
theorem Q.incl (p : Q W A) (e : Incl W V) : Q V A := p.extend (.fromIncl e)
theorem P.incl (p : P W g) (e : Incl W V) : P V g := p.extend (.fromIncl e)
theorem Q.all : Q W (fun i => i < q) :=
  fun V _ _ h => Nat.lt_of_le_of_lt h V.less

theorem forceQ (hc : 1 ≤ c) (sv : Saved W V k)
    (a : ∀ U, U.h = k → Incl W U → ∀ i, i ≤ U.x → A i) : Q V A := by
  intro X x i h
  obtain ⟨Y,y,l,r⟩ := Reach.restore sv hc x
  exact a _ y l _ (Nat.le_trans h r.le)

theorem forceP (hc : 3 ≤ c) (sv : Saved W V k)
    (a : ∀ U, U.h = k → Incl W U →
      ∀ A, Q U A → ∃ Z, Reach 2 U Z ∧ Q Z (A ∘ g)) : P V g := by
  intro X x A p
  obtain ⟨Y,y,l,r⟩ := Reach.restore sv hc x
  obtain ⟨D,e,b⟩ := a _ y l A (p.extend (r.weaken (by decide)))
  exact ⟨_,r.trans e,b⟩

theorem forceG (hc : 5 ≤ c) (sv : Saved W V k)
    (a : ∀ U, U.h = k → Incl W U →
      ∀ g, P U g → ∃ Z, Reach 4 U Z ∧ P Z (transform s g)) : G V s := by
  intro X x g p
  obtain ⟨Y,y,l,r⟩ := Reach.restore sv hc x
  obtain ⟨D,e,b⟩ := a _ y l g (p.extend (r.weaken (by decide)))
  exact ⟨_,r.trans e,b⟩

theorem successorP (hc : 3 ≤ c) (hk : 4 ≤ k) (sv : Saved W V k) :
    P V Nat.succ := by
  apply forceP hc sv
  intro U e l A p
  obtain ⟨X,b,h,_,s⟩ := U.save (by omega)
  refine ⟨_,.fromIncl b,forceQ (by omega) s ?_⟩
  intro Z z g m u
  obtain ⟨Y,v,_,w⟩ := Z.raise (by omega)
  have lt := Nat.lt_of_lt_of_le Nat.lt_two_pow_self w
  exact (p.incl (g.trans v)).now (Nat.lt_of_le_of_lt u lt)

/-- A chain of up to x-1 implications at height k only needs one
    additional unit of height. The chain runs across siblings. -/
theorem siblings (T : Nat → World (.count q) c → Prop) (hw : W.h = k+1) (hm : m < W.x)
    (start : ∀ V, V.h = k → Incl W V → T 0 V)
    (step : ∀ i, i < m → ∀ X Y, X.h = k → Incl W X → Saved X Y k → T i X → T (i+1) Y) :
    ∃ V, V.h = k ∧ Incl W V ∧ T m V := by
  have run (j) (le : j ≤ m) :
      ∃ V, V.h = k ∧ Incl W V ∧ V.x = W.x ∧ V.A = grow k W.A j ∧ T j V := by
    induction j with
    | zero =>
      obtain ⟨V,a,b,d,e,_⟩ := W.down hw (j:=0) (by omega)
      exact ⟨V,b,a,e,d,start _ b a⟩
    | succ j ih =>
      obtain ⟨V,b,a,e,d,t⟩ := ih (by omega)
      obtain ⟨Y,i,f,r,l,_⟩ := W.down hw (j:=j+1) (by omega)
      have sv : Saved V Y k := .of_put .num (by omega) (by rw [r,grow,d])
      exact ⟨_,f,i,l,r,step j le _ _ b a sv t⟩
  obtain ⟨V,h,l,_,_,t⟩ := run m (Nat.le_refl _)
  exact ⟨V,h,l,t⟩


/-- One obligation for every member, in order and with repetitions. -/
theorem runP (hc : 5 ≤ c) (pg : P W g) (hw : W.h = k+1) (xs : List Node)
    (hm : xs.length < W.x)
    (next : ∀ U, U.h = k → Incl W U →
        ∀ s ∈ xs, ∃ Y, Reach 5 U Y ∧ G Y s) :
    ∃ Y, Incl W Y ∧ P Y (fold xs g) := by
  let T := fun i (V : World (.count q) c) => P V (fold (xs.take i) g)
  have b : ∀ V, V.h = k → Incl W V → T 0 V := by
    intro V _ a; change P V (fold (xs.take 0) g)
    rw [List.take_zero]; exact pg.incl a
  have step : ∀ i, i < xs.length → ∀ X Y, X.h = k → Incl W X → Saved X Y k →
      T i X → T (i+1) Y := by
    intro j hj X Y hx lx sv z
    change P Y (fold (xs.take (j+1)) g)
    rw [List.take_succ_eq_append_getElem hj,fold_append]
    apply forceP (by omega) sv
    intro U hu l A a
    obtain ⟨M,r,u⟩ := next U hu (lx.trans l) xs[j] (List.getElem_mem hj)
    have z' : P X (fold (xs.take j) g) := z
    obtain ⟨N,b,n⟩ := u M (.id _) _
      ((z'.incl l).extend (r.weaken (by decide)))
    have path : Reach 2 U N := (r.weaken (by decide : 4 ≤ 5) |>.trans b).weaken (by decide)
    obtain ⟨D,f,y⟩ := n _ (.id _) _ (a.extend (path.weaken (by decide)))
    exact ⟨_,path.trans f,y⟩
  obtain ⟨Y,_,l,h⟩ := siblings T hw hm b step
  unfold T at h
  rw [List.take_length] at h
  exact ⟨_,l,h⟩

/-- The m copies of a successor use their current argument independently. -/
theorem runQ (hc : 1 ≤ c) (a : Q W A) (hw : W.h = k+1) (hm : m < W.x)
    (v : NFun)
    (eval : ∀ U, U.h = k → Incl W U → ∀ x, x ≤ U.x →
      ∃ (Y : World (.count q) c) (f : NFun), Reach 1 U Y ∧ P Y f ∧ f x = v x) :
    A (iter v m m) := by
  let T := fun j (V : World (.count q) c) => Q V (fun i => A (iter v i j))
  have b : ∀ V, V.h = k → Incl W V → T 0 V := by
    intro V _ l; exact a.incl l
  have step : ∀ j, j < m → ∀ X Y, X.h = k → Incl W X → Saved X Y k →
      T j X → T (j+1) Y := by
    intro j _ X Y _ lx sv t
    refine forceQ (A:=fun i => A (iter v i (j+1))) hc sv ?_
    intro U hu l i hi
    obtain ⟨M,f,r,p,e⟩ := eval U hu (lx.trans l) i hi
    have t' : Q X (fun n => A (iter v n j)) := t
    obtain ⟨D,d,k⟩ := p _ (.id _) _ ((t'.incl l).extend r)
    have u := k.now (Nat.le_trans hi (Nat.le_trans r.le d.le))
    change A (iter v (f i) j) at u
    rw [iter_shift,←e]
    exact u
  obtain ⟨Y,_,l,t⟩ := siblings T hw hm b step
  exact Q.now (A:=fun i => A (iter v i m)) (m:=m) t (Nat.le_trans (Nat.le_of_lt hm) l.le)

end
end BBZ.Fast
