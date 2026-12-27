From Higher Require Import Core.

Definition stride (q:State) (b:bool) :=
  match q,b with
  | A,false => right true L | A,true => right true F
  | B,false => right true K | B,true => left false C
  | C,false => left false E | C,true => left false B
  | D,false => right true A | D,true => left true D
  | E,false => right true Z | E,true => right true A
  | F,false => right true G | F,true => left true B
  | G,false => left true L | G,true => left true B
  | H,false => left false I | H,true => left false H
  | I,false => right true J | I,true => left false D
  | J,false => right true J | J,true => left false K
  | K,false => right false L | K,true => left false I
  | L,false => right true A | L,true => left true H
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.
Definition strideN (q:State) (b:bool) :=
  match q,b with
  | A,false => right true B | A,true => right true C
  | B,false => right true A | B,true => left true D
  | C,false => right true E | C,true => left true F
  | D,false => left false G | D,true => left false D
  | E,false => left true B | E,true => left true F
  | F,false => right true H | F,true => left false I
  | G,false => right true J | G,true => left false K
  | H,false => right false B | H,true => left false G
  | I,false => left false L | I,true => left false F
  | J,false => right true J | J,true => left false H
  | K,false => right true A | K,true => left true K
  | L,false => right true Z | L,true => right true A
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.
Definition strideID q :=
  match q with
  | A => A | B => F | C => I | D => K | E => L | F => C | G => E | H => D | I => G | J => J | K => H | L => B
  | Mm => Mm | Nn => Nn | Z => Z end.
Lemma code : isocode stride strideN strideID false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Record windows (t:TM) : Prop := mkWindows {
   shared : common t C H I D;
   wi0 : forall r, runs t 1 (CL nil I r) (CR (c1 nil) J r);
   wj0 : forall l r, runs t 1 (CR l J (c0 r)) (CR (c1 l) J r);
   wj11 : forall l r, runs t 3 (CR (c1 (c1 l)) J (c1 (c1 r))) (CL l D (V (R r)));
   wa101 : forall l r, runs t 4 (CR l A (c1 (R r))) (CL (c1 l) C (R r));
   wc10 : forall l r, runs t 2 (CL (c0 (c1 l)) C r) (CR (c1 l) A (c0 r))
}.
Definition terminal (t:TM) := forall r, runs t 2 (CL nil C r) (CR (c1 nil) Z (c0 r)).
Lemma local_ok : windows stride.
Proof. constructor; [constructor; intros [] []|intros []| | | | ]; try intros [] []; reflexivity. Qed.
Lemma terminates : terminal stride.
Proof. intros []; reflexivity. Qed.

Section Macros.
Variable m : TM.
Hypothesis P : windows m.
Hypothesis Q : terminal m.
Local Notation loco := (shared _ P).
Lemma scanJ n l r : runs m n (CR l J (zeros n r)) (CR (ones n l) J r).
Proof.
  revert l. induction n; intros l; [reflexivity|].
  via (wj0 _ P l (zeros n r)). cbn [ones]. rewrite <- c1_comm. last (IHn _). all:lia.
Qed.
Definition rt n := 4*n+12.
Definition se a := 10*a+14.
Definition out s z := CR (c1 nil) Z (c0 (zeros (2*s) (R z))).
Lemma out_score s z : score (out s z) = 2+count z.
Proof. unfold out,R. rewrite scoreR,count0,count_zeros,count0. reflexivity. Qed.
Lemma doneY s z : runs m (2*s+5) (Y s (U z)) (out s z).
Proof.
  via (a11 loco _ _).
  via (scanC _ _ _ _ _ loco s nil _).
  last (Q _). all:lia.
Qed.
Lemma reset_head j n z : runs m (2*n+6) (X j n (R z))
  (CL (c0 (ones j nil)) C (zeros (2*(n+1)) (R z))).
Proof.
  via (wa101 _ P _ _). rewrite seg_ones.
  replace (c1 (ones (2*n+1) (c0 (ones j nil)))) with (ones (2*(n+1)) (c0 (ones j nil)))
    by (replace (2*(n+1)) with (S (2*n+1)) by lia; reflexivity).
  last (scanC _ _ _ _ _ loco (n+1) _ _). all:lia.
Qed.
Lemma reset_zero n z : runs m (2*n+8) (X 0 n (R z)) (out (n+1) z).
Proof. via (reset_head 0 n z). last (Q _). all:lia. Qed.
Lemma reset_pos j n z : 0 < j -> runs m (rt n) (X j n (R z))
  (CR (ones (2*(n+2)+j) nil) A (c1 z)).
Proof.
  destruct j as [|j]; [lia|]. intros _.
  via (reset_head (S j) n z). via (wc10 _ P (ones j nil) _).
  rewrite <- ones_cat.
  replace (c0 (zeros (2*(n+1)) (R z))) with (zeros (2*(n+2)) (c1 z))
    by (unfold R; rewrite c0_comm; replace (2*(n+2)) with (S (S (2*(n+1)))) by lia; reflexivity).
  last (scanA _ _ _ _ _ loco (n+2) _ _). all:unfold rt; lia.
Qed.
Lemma reset_odd k n z : runs m (rt n) (X (2*k+1) n (R z)) (X 0 (n+k+2) z).
Proof.
  unfold X at 2. rewrite seg_ones.
  replace (2*(n+k+2)+1) with (2*(n+2)+(2*k+1)) by lia.
  apply reset_pos. lia.
Qed.
Lemma reset_even k n z : 0 < k -> runs m (rt n) (X (2*k) n (R z)) (Y (n+k+2) z).
Proof.
  intros Hk. unfold Y. replace (2*(n+k+2)) with (2*(n+2)+2*k) by lia.
  apply reset_pos. lia.
Qed.

Lemma seed a z : runs m (se a) (CR (ones a nil) A (c1 (V z))) (X a 0 (V (R z))).
Proof.
  via (erase _ _ _ _ _ loco a nil z).
  via (wi0 _ P _). via (scanJ (a+2) _ _).
  replace (ones (a+2) (c1 nil)) with (c1 (c1 (ones (S a) nil)))
    by (rewrite c1_comm; replace (a+2) with (S (S a)) by lia; reflexivity).
  via (wj11 _ P _ _). via (foldD _ _ _ _ _ loco (S a) nil _).
  last (incs0 _ _ _ _ _ loco a 0 (V (R z))). all:unfold se,ut; lia.
Qed.
Definition zerot n := se (2*n+1)+odd_time n 0+rt (Odd n 0).
Definition even_time := prices baseE zerot 0.
Lemma zero_call : call m 0 baseE zerot.
Proof.
  intros n z. unfold X at 1. rewrite seg_ones.
  via (seed (2*n+1) z).
  via (call_odd _ _ _ _ _ loco n 0 (R z)).
  last (reset_odd _ _ _). all:unfold zerot; lia.
Qed.
Lemma even_call k : call m (2*k) (Even k) (even_time k).
Proof.
  pose proof (chain _ _ _ _ _ loco _ _ _ zero_call k) as Hk.
  rewrite Nat.add_0_r in Hk. exact Hk.
Qed.
Definition gt s := se (2*s)+even_time s 0+rt (Even s 0).
Lemma single s z : 0 < s -> runs m (gt s) (Y s (V z)) (Y (Gfun s) z).
Proof.
  intros Hs. via (seed (2*s) z). via (even_call s 0 (R z)).
  last (reset_even _ _ _ Hs). all:unfold gt; lia.
Qed.
Lemma multi k s z : 0 < s ->
  runs m (spent Gfun gt k s) (Y s (vs k z)) (Y (Nat.iter k Gfun s) z).
Proof.
  intros Hs. revert z. induction k; intros z; [reflexivity|].
  rewrite vs_more. via (IHk (V z)).
  assert (Hpos: 0 < Nat.iter k Gfun s)
    by (pose proof (iter_fast _ _ k s Gfast); lia).
  last (single _ _ Hpos). all:reflexivity.
Qed.

Definition endX k n := match k with 0 => out (n+1) (U nil) | _ => out (n+k+2) nil end.
Definition postX k n := match k with 0 => 2*n+8 | _ => 6*n+2*k+21 end.
Lemma closeX k n : runs m (postX k n) (X (2*k) n (R (U nil))) (endX k n).
Proof.
  destruct k as [|k]; [apply reset_zero|].
  via (reset_even (S k) n (U nil) (Nat.lt_0_succ _)).
  last (doneY _ _). all:unfold postX,rt; lia.
Qed.
End Macros.
Definition startX x := X (2*x) (2*x) (V (R (U nil))).
Definition Tmain x := even_time x (2*x)+postX x (Even x (2*x)).
Definition startY x := Y (2*x+1) (vs (x+1) (U nil)).
Definition Titer x := spent Gfun gt (x+1) (2*x+1)+(2*Nat.iter (x+1) Gfun (2*x+1)+5).

Theorem primary x :
  Fww x < Tmain x /\
  exists d, runs strideN (Tmain x) (startX x) d /\
            state d = Z /\ score d = match x with 0 => 3 | _ => 2 end.
Proof.
  assert (Hd : runs stride (Tmain x) (startX x) (endX x (Even x (2*x)))).
  { unfold Tmain,startX. eapply cat; [apply (even_call _ local_ok)|apply (closeX _ local_ok terminates)]. }
  split.
  - pose proof (primary_lower x) as Hm.
    unfold Tmain. remember (Even x (2*x)) as v. destruct x; unfold postX; lia.
  - exists (translate strideID false (endX x (Even x (2*x)))). split.
    + exact (trans_run code Hd).
    + rewrite trans_score. destruct x; split; try reflexivity; unfold endX; rewrite out_score; reflexivity.
Qed.
Theorem iterated x :
  Fww1 x < Titer x /\
  exists d, runs strideN (Titer x) (startY x) d /\ state d = Z /\ score d = 2.
Proof.
  assert (Hd : runs stride (Titer x) (startY x) (out (Nat.iter (x+1) Gfun (2*x+1)) nil)).
  { unfold Titer,startY. eapply cat; [apply (multi _ local_ok); lia|apply (doneY _ local_ok terminates)]. }
  split.
  - unfold Titer. pose proof (even_lower x). lia.
  - exists (translate strideID false (out (Nat.iter (x+1) Gfun (2*x+1)) nil)).
    split; [exact (trans_run code Hd)|].
    rewrite trans_score, out_score. split; reflexivity.
Qed.
Print Assumptions primary.
Print Assumptions iterated.
