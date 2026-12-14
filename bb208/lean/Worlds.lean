import Estimates

/-! The same simulation works in two modes. Counting uses an actual strict
output cutoff. Comparison with provable orders keeps a growing set of
numbers whose predecessors cannot all be accommodated in the current tree.
The first c native positions are public in either mode. -/
set_option autoImplicit false
namespace BBZ
noncomputable section

def Public (A : Tab) (c : Nat) :=
  ∀ ⦃p⦄, p < c → p < A.length ∧ Home A p ∧ c ≤ level A p

/-- Rank comparison without an ordinal library. A label fits if every
    predecessor fits strictly below it, with no requirement that the
    child chosen for different predecessors be different. -/
inductive FitsBelow (r : Nat → Nat → Prop) : Node → Nat → Prop where
  | branch {s i} (t : Nat → Node) : (∀ j, r j i → Child (t j) s) →
      (∀ j, r j i → FitsBelow r (t j) j) → FitsBelow r s i
  | up {s y i} : Child y s → FitsBelow r y i → FitsBelow r s i

theorem FitsBelow.previous {r : Nat → Nat → Prop} {s i j} (f : FitsBelow r s i) (h : r j i) :
    ∃ y, Child y s ∧ FitsBelow r y j := by
  induction f with
  | branch t a b _ => exact ⟨_,a j h,b j h⟩
  | up e _ ih =>
    obtain ⟨_,v,k⟩ := ih h
    exact ⟨_,e,.up v k⟩

inductive Budget where
  | count (n : Nat)
  | order (r : Nat → Nat → Prop)

def Budget.permits : Budget → Node → Nat → (Nat → Prop) → Prop
  | .count n, s, x, E => F s x < n ∧ ∀ i, ¬ E i
  | .order r, s, _, E => ∀ i, E i → ¬ FitsBelow r s i

theorem Budget.permits.child {q : Budget} {s y x z E} (b : q.permits s x E)
    (e : Child y s) (l : F y z < F s x) : q.permits y z E := by
  cases q with
  | count _ => exact ⟨Nat.lt_trans l b.1,b.2⟩
  | order _ => exact fun i h a => b i h (.up e a)

structure World (q : Budget) (c : Nat) where
  h : Nat
  A : Tab
  x : Nat
  legal : Legal A
  good : Good ⟨h,A⟩
  cut : Nat → Prop
  bound : q.permits ⟨h,A⟩ x cut
  pos : 2 ≤ x
  pub : Public A c

variable {q : Budget} {c h p k d l i j a b : Nat} {A U : Tab}
variable {W Y Z : World q c} {f g : Nat → Nat}

theorem Public.len (w : Public A c) : c ≤ A.length := by
  apply Classical.byContradiction; intro l
  have e := Nat.lt_of_not_ge l
  exact Nat.lt_irrefl _ (w e).1

theorem Public.add (w : Public A c) (R : Tab) : Public (A++R) c := by
  intro p hp
  obtain ⟨m,n,t⟩ := w hp
  exact ⟨by simp; omega,by unfold Home; rw [cell_left _ m]; exact n,
    by unfold level; rw [cell_left _ m]; exact t⟩

theorem grow_prefix (k : Nat) (A : Tab) (j) : ∃ R, grow k A j = A++R := by
  induction j with
  | zero => exact ⟨[],(List.append_nil _).symm⟩
  | succ j ih =>
    obtain ⟨R,e⟩ := ih
    rw [grow,put,e,List.append_assoc]; exact ⟨_,rfl⟩

theorem Public.grow (w : Public A c) (k j : Nat) : Public (grow k A j) c := by
  obtain ⟨R,e⟩ := grow_prefix k A j
  rw [e]
  exact w.add R

theorem World.less {n : Nat} (W : World (.count n) c) : W.x < n :=
  Nat.lt_trans (F_lt W.good _) W.bound.1

def Keeps (W Y : World q c) := ∀ i, W.cut i → Y.cut i
theorem Keeps.trans (a : Keeps W Y) (b : Keeps Y Z) : Keeps W Z :=
  fun i x => b i (a i x)
theorem Keeps.eq (e : Y.cut = W.cut) : Keeps W Y := fun _ a => e.symm ▸ a
theorem Keeps.num {n} {W Y : World (.count n) c} : Keeps W Y :=
  fun i a => False.elim (W.bound.2 i a)

/-- In addition to the map on positions, every physical row has a translated
copy. That row need not be at the image of its position. -/
structure Ext (W Y : World q c) (d : Nat) (f : Nat → Nat) : Prop where
  le : W.x ≤ Y.x
  map : Maps W.A Y.A f
  copies : ∀ r ∈ W.A, Row.shift f r ∈ Y.A
  keeps : Keeps W Y
  fixes : ∀ ⦃v : Nat⦄, v < d → f v = v

theorem Ext.weaken (e : Ext W Y d f) (l : k ≤ d) : Ext W Y k f :=
  ⟨e.le,e.map,e.copies,e.keeps,fun _ h => e.fixes (Nat.lt_of_lt_of_le h l)⟩
theorem Ext.comp (e : Ext W Y d f) (a : Ext Y Z d g) : Ext W Z d (g ∘ f) where
  le := Nat.le_trans e.le a.le
  map := a.map.comp e.map
  copies r hr := by
    have t := a.copies _ (e.copies r hr)
    rw [shift_twice] at t
    exact t
  keeps := e.keeps.trans a.keeps
  fixes _ hv := by simp [e.fixes hv,a.fixes hv]

def Incl (W Y : World q c) := ∀ d, Ext W Y d id

theorem Incl.refl (W : World q c) : Incl W W :=
  fun _ => ⟨Nat.le_refl _,.refl _,fun r hr => by rwa [shift_id],.eq rfl,fun _ _ => rfl⟩
theorem Incl.trans (e : Incl W Y) (a : Incl Y Z) : Incl W Z :=
  fun d => (e d).comp (a d)
theorem Incl.le (e : Incl W Y) : W.x ≤ Y.x := (e 0).le
theorem Incl.keeps (e : Incl W Y) : Keeps W Y := (e 0).keeps
theorem Incl.of_add (cut : Keeps W Y) (le : W.x ≤ Y.x) (eq : Y.A = W.A++U) : Incl W Y := by
  intro d
  refine ⟨le,?_,?_,cut,fun _ _ => rfl⟩
  · rw [eq]; exact Maps.left _ _
  · intro r hr
    rw [eq,shift_id]; exact List.mem_append_left _ hr

/-- The numerical input and the public prefix are preserved by a growth,
provided the chosen counter does not exceed the actual child input. -/
theorem World.batch (W : World q c) (hk : W.h = k+1) (hj : j < W.x)
    (ha : W.x ≤ a) (av : a ≤ before k W.A j W.x) :
    ∃ Y : World q c, Incl W Y ∧ Y.h = k ∧ Y.A = grow k W.A j ∧ Y.x = a ∧ Y.cut = W.cut := by
  have ok := W.good
  have hb := W.bound
  rw [hk] at ok hb
  have jlt := Nat.lt_of_lt_of_le hj (between_ge ok _)
  let Y : World q c := ⟨k,grow k W.A j,a,W.legal.grow k j,ok.inv (.lower j),
    W.cut,hb.child (.lower j) (F_grow ok jlt av),Nat.le_trans W.pos ha,W.pub.grow k j⟩
  obtain ⟨R,e⟩ := grow_prefix k W.A j
  exact ⟨Y,Incl.of_add (U:=R) (.eq rfl) ha e,rfl,rfl,rfl,rfl⟩

theorem World.down (W : World q c) (hk : W.h = k+1) (hj : j < W.x) :
    ∃ Y : World q c, Incl W Y ∧ Y.h = k ∧ Y.A = grow k W.A j ∧ Y.x = W.x ∧ Y.cut = W.cut := by
  have ok := W.good
  rw [hk] at ok
  exact W.batch hk hj (Nat.le_refl _) (before_ge ok j _)

theorem World.descend (W : World q c) (le : h ≤ W.h) :
    ∃ Y : World q c, Incl W Y ∧ Y.h = h ∧ Y.A = W.A ∧ Y.x = W.x := by
  generalize he : W.h = k at le
  induction le generalizing W with
  | refl => exact ⟨W,.refl _,he,rfl,rfl⟩
  | step _ ih =>
    obtain ⟨Z,e,d,u,x,_⟩ := W.down he (j:=0) (Nat.lt_of_lt_of_le (by decide) W.pos)
    obtain ⟨Y,t,p,a,b⟩ := ih Z d
    exact ⟨Y,e.trans t,p,a.trans u,b.trans x⟩


def Saved (W Y : World q c) (k : Nat) :=
  W.x ≤ Y.x ∧ Row.mk k W.A id ∈ Y.A ∧ Keeps W Y

theorem Saved.of_put (cut : Keeps W Y) (le : W.x ≤ Y.x) (e : Y.A = put k W.A) : Saved W Y k :=
  ⟨le,by simp [e,put],cut⟩

theorem World.save (W : World q c) (pos : 0 < W.h) :
    ∃ Y : World q c, Incl W Y ∧ Y.h+1 = W.h ∧ Y.A = put Y.h W.A ∧
      Saved W Y Y.h := by
  obtain ⟨k,hk⟩ : ∃ k, W.h = k+1 := ⟨W.h-1,by omega⟩
  obtain ⟨Y,le,h,e,_⟩ := W.down hk (j:=1) W.pos
  have ea : Y.A = put Y.h W.A := by rw [h]; exact e
  exact ⟨Y,le,by omega,ea,.of_put le.keeps le.le ea⟩

theorem World.raise (W : World q c) (pos : 3 ≤ W.h) :
    ∃ Y : World q c, Incl W Y ∧ Y.h+1 = W.h ∧ 2^W.x ≤ Y.x := by
  obtain ⟨k,hk⟩ : ∃ k, W.h = k+1 := ⟨W.h-1,by omega⟩
  have ok := W.good
  rw [hk] at ok
  have lb := F_exp (ok.inv (.lower 0)) (by change 2 ≤ k; omega)
    (Nat.le_trans (by decide : 1 ≤ 2) W.pos)
  have av := Nat.le_trans (Nat.le_of_lt lb) (before_one ok W.x)
  obtain ⟨Y,e,h,_,x,_⟩ := W.batch hk W.pos (Nat.le_of_lt Nat.lt_two_pow_self) av
  exact ⟨Y,e,by omega,Nat.le_of_eq x.symm⟩

theorem World.restore (W Y : World q c) (cut : Keeps W Y) (le : W.x ≤ Y.x)
    (row : Row.mk k W.A f ∈ Y.A) (hp : p < W.A.length)
    (hn : Home W.A p) (fe : f p = p) :
    ∃ (Z : World q c) (u : Nat → Nat), Z.h = k ∧ Incl W Z ∧ Ext Y Z p u ∧
      Child ⟨Z.h,Z.A⟩ ⟨Y.h,Y.A⟩ ∧
      ∀ ⦃j⦄, j < W.A.length → level W.A j < level W.A p → u (f j) = j := by
  have pass : Passes (.mk k W.A f) p := ⟨hp,hn,fe⟩
  have ga : Gate Y.A W.A f p := Y.legal.gate row hp hn fe
  let u := move W.A f p
  let Z : World q c := ⟨k,glue W.A Y.A u,Y.x,ga.legal,
    Y.good.inv (.ret row pass),
    Y.cut,Y.bound.child (.ret row pass) (F_ret Y.good (mem_return row pass) _),
    Y.pos,W.pub.add _⟩
  refine ⟨Z,u,rfl,Incl.of_add (U:=Y.A.map (Row.shift u)) cut le rfl,
    ⟨Nat.le_refl _,ga.moves,?_,.eq rfl,?_⟩,.ret row pass,fun _ b l => ga.lowInv ⟨b,l⟩⟩
  · intro a ha
    exact List.mem_append_right _ (List.mem_map.mpr ⟨a,ha,rfl⟩)
  · intro i hi
    simp [u, move,hi]

theorem Saved.recover (sv : Saved W Y k) (hp : p < c) (e : Ext Y Z (p+1) f) :
    ∃ (D : World q c) (u : Nat → Nat), D.h = k ∧ Incl W D ∧ Ext Z D p u ∧
      Child ⟨D.h,D.A⟩ ⟨Z.h,Z.A⟩ ∧
      ∀ ⦃j⦄, j < W.A.length → level W.A j < c → u (f j) = j := by
  obtain ⟨lt,hn,sh⟩ := W.pub hp
  have row : Row.mk k W.A f ∈ Z.A := e.copies _ sv.2.1
  obtain ⟨D,u,hh,inc,out,child,fix⟩ := W.restore Z (sv.2.2.trans e.keeps) (Nat.le_trans sv.1 e.le) row lt hn
    (e.fixes (Nat.lt_succ_self _))
  exact ⟨D,u,hh,inc,out,child,fun _ j l => fix j (Nat.lt_of_lt_of_le l sh)⟩

/-- All positions added in a growth are native, so in particular the first
  c positions have high enough levels at the initialization below. -/
theorem new_public (k i : Nat) (hk : c ≤ k) :
    ∀ p, p < i+1 → Home (grow c (put k []) i) p ∧ c ≤ level (grow c (put k []) i) p := by
  induction i with
  | zero =>
    intro p hp
    have eq : p = 0 := by omega
    subst p
    exact ⟨rfl,hk⟩
  | succ i ih =>
    intro p hp
    rw [grow]
    by_cases l : p < i+1
    · have b : p < (grow c (put k []) i).length := by simp; omega
      unfold Home level
      rw [cell_put _ b]
      exact ih p l
    · have e : p = (grow c (put k []) i).length := by simp; omega
      unfold Home level
      rw [e,cell_new]
      exact ⟨rfl,Nat.le_refl _⟩

theorem initial (n c : Nat) (hn : c+2 ≤ n) :
    ∃ W : World (.count (B n)) c, c ≤ W.h ∧ n ≤ W.x := by
  cases n with
  | zero => omega
  | succ h =>
    have ok := root_good (h+1)
    have u : F ⟨h,put h []⟩ (B h) < B (h+1) :=
      F_grow ok (j:=1) (n:=2) (by simp) (before_one ok 2)
    have good : Good ⟨h,put h []⟩ := ok.inv (.lower 1)
    have descend (k : Nat) (hk : k ≤ h) :
        Good ⟨k,put h []⟩ ∧ F ⟨k,put h []⟩ (B h) < B (h+1) := by
      have fact (i : Nat) (g : Good ⟨i,put h []⟩)
          (x : F ⟨i,put h []⟩ (B h) < B (h+1)) (m : k ≤ i) :
          Good ⟨k,put h []⟩ ∧ F ⟨k,put h []⟩ (B h) < B (h+1) := by
        induction m with
        | refl => exact ⟨g,x⟩
        | step _ ih =>
          have t := between_ge g (B h)
          have b := B_ge h
          exact ih (g.inv (.lower 0)) (Nat.lt_trans
            (F_grow g (j:=0) (n:=B h) (Nat.lt_of_lt_of_le (by omega : 0 < B h) t) (before_ge g 0 (B h))) x)
      exact fact h good u hk
    obtain ⟨g,x⟩ := descend (c+1) (by omega)
    have t := between_ge g (B h)
    have b := B_ge h
    have hg := F_grow g (j:=c) (n:=B h) (by omega) (before_ge g _ _)
    have pub : Public (grow c (put h []) c) c := by
      intro p hp
      exact ⟨by simp;omega,new_public h c (by omega) p (by omega)⟩
    let W : World (.count (B (h+1))) c := ⟨c,_,B h,(Legal.empty.put h).grow c c,
      g.inv (.lower c),fun _ => False,⟨Nat.lt_trans hg x, fun _ => id⟩,by omega,pub⟩
    exact ⟨W,Nat.le_refl _,by change h+1 ≤ B h;omega⟩

end
end BBZ
