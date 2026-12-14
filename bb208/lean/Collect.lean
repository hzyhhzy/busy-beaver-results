import Numbers

/-! Full comprehension. The missing direction in a naive closure model
is reflection of membership when the argument was allocated *after* the set.
A private return restores this argument by its level. -/
set_option autoImplicit false
namespace BBZ
noncomputable section
open FiniteTypes FiniteTypes.Lev

variable {q : Budget} {c d h l p i j : Nat} {k t : Lev} {g b : Ctx}
variable {W Y Z : World q c} {f u : Nat → Nat}

variable {e : Env q c g} {A C : Form g} {Γ Δ : Hyps g}

def mark (W : World q c) (k : Lev) (p : Nat) : Prop :=
  p < W.A.length ∧ Home W.A p ∧ level W.A p = typeSlot (.pwr k)

def entry (D : Form (k::g)) (e : Env q c g) (p : Nat) : Nm q c (pwr k) :=
  some (p,p,fun P z => Sat D P (push e z))

variable {D : Form (k::g)} {a : Nm q c k}

theorem mark.good (b : mark W k p) (D : Form (k::g)) (e : Env q c g) :
    GoodName W (pwr k) (entry D e p) := ⟨b.1,b.2.2⟩

theorem mark.incl (b : mark W k p) (i : Incl W Y) : mark Y k p := by
  obtain ⟨hp,nt,l⟩ := b
  exact ⟨(i 0).map.into hp,((congrArg List.length ((i 0).map.base hp)).trans nt),
    ((i 0).map.lvl hp).trans l⟩

def atom (k : Lev) (g : Ctx) : Form (k::pwr k::g) := .mem (.s .z) .z
def body (D : Form (k::g)) := D.ren (keepArg k (pwr k))
def matrix (D : Form (k::g)) := Form.iffF (atom k g) (body D)
def pairEnv (D : Form (k::g)) (e : Env q c g) (p : Nat) (a : Nm q c k) :=
  push (push e (entry D e p)) a

theorem deliver (b : mark W k p) (h : 0 < W.h) (w : GoodName W k a)
    (v : Sat ((body D).conj (atom k g).neg) W (pairEnv D e p a)) : False := by
  obtain ⟨t,nm⟩ := v
  have t0 : Sat D W (push e a) := (sat_keep D _ _).mp t
  obtain ⟨Y,y,_,_,sv⟩ := W.save h
  have mem : Bel Y k (entry D e p) a :=
    ⟨W,Y.h,id,a,y.le,y.keeps,b.1,b.2.1,b.2.2,sv.2.1,rfl,w,moveName_id _,t0⟩
  exact (Sat.incl (A:= (atom k g).neg) nm y).conflict mem

/-- The witness row may have a different source from the creation table.
It suffices that the return fixes the old environment and undoes the map on
the witness, whose level is strictly lower. -/
theorem reflect_entry (v : Wf W e) (r : rank D.neg ≤ W.A.length)
    (m : Bel Y k (entry D e W.A.length) a)
    (na : Sat D.neg Y (push e a)) : False := by
  obtain ⟨P,s,f,z,le,kp,hp,home,lvl,row,fix,ok,mz,t⟩ := m
  obtain ⟨Z,u,_,inc,back,_,inv⟩ := P.restore Y kp le row hp home fix
  have low : typeSlot k < level P.A W.A.length := by
    rw [lvl,typeSlot]; exact Nat.lt_succ_self _
  have uz := Undo.name z ok low (show Undo P (level P.A W.A.length) f u from inv)
  have ua : moveName u k a = z := mz ▸ uz
  have e0 := v.fixed (u:=u) (fun _ j => back.fixes j)
  have n := na.sub (back.weaken r)
  rw [act_push,e0,ua] at n
  exact n.conflict (Sat.incl (A:=D) t inc)

theorem reflect_body (v : Wf W e) (r : rank D.neg ≤ W.A.length)
    (t : Sat ((atom k g).conj (body D).neg) Y (pairEnv D e W.A.length a)) : False := by
  obtain ⟨b,u⟩ := t
  exact reflect_entry v r (a:=a) b ((sat_keep D.neg a _).mp u)


theorem matrix_after_save (v : Wf W e) (r : rank D+5 < c)
    (l : high (k::pwr k::g) < c) (vY : Wf Y e)
    (b : mark Y k W.A.length) (w : GoodName Y k a)
    (sv : Saved Y Z h) (hh : 0 < h) :
    Sat (matrix D) Z (pairEnv D e W.A.length a) := by
  have env : Wf Y (pairEnv D e W.A.length a) := (vY.push (b.good D e)).push w
  have first : rank ((atom k g).conj (body D).neg) < c := by
    simp only [rank,atom,body,rank_ren];omega
  have second : rank ((body D).conj (atom k g).neg) < c := by
    simp only [rank,atom,body,rank_ren];omega
  have pub := W.pub.len
  constructor
  · apply sv.neg first l env
    intro V _ _ t
    exact reflect_body v (by rw [rank];omega) t
  · apply sv.neg second l env
    intro V hv i t
    have w' := w.move (i 0)
    rw [moveName_id] at w'
    exact deliver (b.incl i) (by omega) w' t

/-- Each new argument can first return to a world of height at least two,
even if the allegedly refuting argument arose in a world of height zero. -/
theorem check_entry (v : Wf W e) (r : rank D+5 < c)
    (l : high (k::pwr k::g) < c) (vY : Wf Y e)
    (b : mark Y k W.A.length) (sv : Saved Y Z (typeSlot (pwr k))) :
    Sat (setDef D) Z (push e (entry D e W.A.length)) := by
  have mr : rank (matrix D).neg < c := by
    simp only [matrix,atom,body,Form.iffF,Form.imp,rank,rank_ren];omega
  have le : high (pwr k::g) < c := by rw [high] at l;omega
  have old := vY.push (b.good D e)
  change Sat (.neg (.ex k (matrix D).neg)) Z (push e (entry D e W.A.length))
  intro U f m no
  obtain ⟨a,va,fail⟩ := no
  obtain ⟨V,u,hV,y,back,_,fix⟩ := sv.recover mr m
  have backNeg := fail.sub back
  rw [act_push,old.undo le fix] at backNeg
  have hv : 2 ≤ V.h := by rw [hV,typeSlot]; exact Nat.succ_le_succ (typeSlot_pos k)
  obtain ⟨T,t,h,_,st⟩ := V.save (by omega)
  exact (backNeg.incl t).conflict
    (matrix_after_save v r l (vY.incl y) (b.incl y) (va.move back) st (by omega))


theorem rank_setDef (D : Form (k::g)) : rank (setDef D) ≤ rank D+4 := by
  simp only [setDef,Form.all,Form.iffF,Form.imp,rank,rank_ren];omega

theorem Saved.later (sv : Saved W Y h) (y : Incl Y Z) : Saved W Z h :=
  ⟨Nat.le_trans sv.1 y.le,(y 0).copies _ sv.2.1,sv.2.2.trans y.keeps⟩

theorem Refutes.collect (D : Form (k::g))
    (p : Refutes (setDef D::more (pwr k) Γ)) : Refutes Γ := by
  obtain ⟨m,p⟩ := p
  refine ⟨m+high (k::pwr k::g)+typeSlot (pwr k)+rank D+8,?_⟩
  intro q c W e hc hh hx he t
  obtain ⟨S,s,d,_,sv⟩ := W.save (by omega)
  obtain ⟨P,b,h,_,_⟩ := S.descend (h:=typeSlot (pwr k)+1) (by omega)
  have l := s.trans b
  have budget := l.le
  obtain ⟨Y,y,_,Ytab,yx,cy⟩ := P.down h P.pos
  obtain ⟨Z,z,_,Ztab,zx,cz⟩ := P.down h (j:=2) (by omega)
  have pr : mark Y k P.A.length := by
    unfold mark Home level
    change Y.A = put (typeSlot (pwr k)) P.A at Ytab
    rw [Ytab,cell_new,put_length]
    exact ⟨Nat.lt_succ_self _,rfl,rfl⟩
  have localSave : Saved Y Z (typeSlot (pwr k)) :=
    Saved.of_put (.eq (cz.trans cy.symm)) (by omega) (by rw [Ztab,Ytab]; rfl)
  have vc := he.incl l
  have m0 := check_entry vc (D:=D) (by omega) (by omega) (vc.incl y) pr localSave
  have mr := rank_setDef D
  have high0 : high g < c := by
    simp only [high] at hc;omega
  have hh0 := sv.later (b.trans z)
  obtain ⟨U,u,hu,i,ext,_,fix⟩ := hh0.recover (p:=rank (setDef D)) (by omega)
    (Incl.refl Z _)
  have en := m0.sub ext
  have fixed : act u e = e := by
    have e0 := he.undo (f:=id) (u:=u) high0 fix
    rwa [act_id] at e0
  rw [act_push,fixed] at en
  have gX := (pr.good D e).move (show Ext Y Z 0 id from
    Incl.of_add (U:=[Row.mk (typeSlot (pwr k)) Y.A id]) (.eq (cz.trans cy.symm)) (by omega)
      (by rw [Ztab,Ytab];rfl) _)
  rw [moveName_id] at gX
  have lt := i.le
  exact p U _ (by omega) (by omega) (by omega) ((he.incl i).push (gX.move ext))
    (((t.incl i).push _).add en)

theorem Refutes.nonempty (k : Lev) (p : Refutes (more k Γ)) : Refutes Γ := by
  cases k with
  | n => exact zero (p.thin fun _ h => .tail _ h)
  | pwr k => exact collect (k:=k) (.ar fun _ => True) (p.thin fun _ h => .tail _ h)

end
end BBZ
