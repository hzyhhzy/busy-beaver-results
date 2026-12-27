From Higher Require Export Levels.

Definition U := c1.
Definition V r := c0 (c0 r).
Definition R r := c0 (c1 r).
Definition vs m r := zeros (2*m) r.
Definition seg j n := ones (2*n) (c1 (c0 (ones j nil))).
Definition X j n z := CR (seg j n) A (c1 z).
Definition Y s z := CR (ones (2*s) nil) A (c1 z).
Definition ut n := 4*n+7.
Definition ot n := 8*n+28.

Record common (t:TM) c h i d : Prop := {
 a00 : forall l r, runs t 2 (CR l A (c0 (c0 r))) (CR (c1 (c1 l)) A r);
 a11 : forall l r, runs t 3 (CR l A (c1 (c1 r))) (CL l c (c0 (c1 r)));
 c11 : forall l r, runs t 2 (CL (c1 (c1 l)) c r) (CL l c (c0 (c0 r)));
 c01 : forall l r, runs t 4 (CL (c1 (c0 l)) c (c0 r)) (CR (c1 (c0 (c1 l))) A r);
 a100 : forall l r, runs t 5 (CR l A (c1 (c0 (c0 r)))) (CL l h (c0 (c1 (c1 r))));
 h1 : forall l r, runs t 1 (CL (c1 l) h r) (CL l h (c0 r));
 h0 : forall l r, runs t 1 (CL (c0 l) h r) (CL l i (c0 r));
 i1 : forall l r, runs t 1 (CL (c1 l) i r) (CL l d (c0 r));
 d1 : forall l r, runs t 1 (CL (c1 l) d r) (CL l d (c1 r));
 d0 : forall l r, runs t 1 (CL (c0 l) d r) (CR (c1 l) A r)
}.
Arguments a00 {t c h i d} _ l r.
Arguments a11 {t c h i d} _ l r.
Arguments c11 {t c h i d} _ l r.
Arguments c01 {t c h i d} _ l r.
Arguments a100 {t c h i d} _ l r.
Arguments h1 {t c h i d} _ l r.
Arguments h0 {t c h i d} _ l r.
Arguments i1 {t c h i d} _ l r.
Arguments d1 {t c h i d} _ l r.
Arguments d0 {t c h i d} _ l r.

Lemma seg_ones j n : seg j n = ones (2*n+1) (c0 (ones j nil)).
Proof. unfold seg. rewrite <- ones_cat. reflexivity. Qed.
Lemma vs_more n r : vs (S n) r = vs n (V r).
Proof. unfold vs. replace (2*S n) with (2*n+2) by lia. rewrite <- zeros_cat. reflexivity. Qed.
Lemma X_score j n z : score (X j n z) = j+2*n+2+count z.
Proof.
  unfold X. rewrite scoreR, seg_ones, count_ones, count0, count_ones. cbn [count]. lia.
Qed.
Lemma Y_score s z : score (Y s z) = 2*s+1+count z.
Proof. unfold Y. rewrite scoreR, count_ones. cbn [count]. lia. Qed.

Definition call (t:TM) j f p :=
  forall n z, runs t (p n) (X j n (V z)) (X j (f n) z).
Fixpoint spent (f p:nat->nat) k n :=
  match k with
  | 0 => 0
  | S m => spent f p m n + p (Nat.iter m f n)
  end.
Definition upcost j (f p:nat->nat) n :=
  2*n+8*j+24+8*Nat.iter (n+2) f 0 + spent f p (n+2) 0.
Fixpoint prices (f p:nat->nat) b i :=
  match i with
  | 0 => p
  | S k => upcost (2*k+b) (tower f k) (prices f p b k)
  end.
Definition odd_time := prices add2 ot 1.

Section Algebra.
Variable t : TM.
Hypothesis any_inc : forall j n z, runs t (ut n) (X j n (U z)) (X (S j) n z).
Hypothesis any_pos : forall j n z, runs t (2*n+j+9)
  (X (S j) n (V z))
  (CR (c1 nil) A (ones j (vs (n+2) (c1 (c1 z))))).

Lemma any_incs k j n z : runs t (k*ut n) (X j n (ones k z)) (X (k+j) n z).
Proof.
  revert j. induction k; intros j; [reflexivity|].
  via (any_inc j n (ones k z)).
  replace (S k+j) with (k+S j) by lia. last (IHk _). all:lia.
Qed.
Lemma any_incs0 k n z : runs t (k*ut n) (X 0 n (ones k z)) (X k n z).
Proof. pose proof (any_incs k 0 n z). now rewrite Nat.add_0_r in H. Qed.

Hypothesis any_scan : forall n l r, runs t (2*n) (CR l A (zeros (2*n) r)) (CR (ones (2*n) l) A r).
Lemma any_base : call t 1 add2 ot.
Proof.
  intros n z. via (any_pos 0 n z).
  via (any_scan (n+2) (c1 nil) (c1 (c1 z))).
  last (any_inc 0 (n+2) z). all:unfold ot,ut; lia.
Qed.

Lemma calls j f p : call t j f p -> forall k n z,
  runs t (spent f p k n) (X j n (vs k z)) (X j (Nat.iter k f n) z).
Proof.
  intros step k n. induction k; intros z; [reflexivity|].
  rewrite vs_more. via (IHk (V z)). last (step _ _). all:reflexivity.
Qed.
Lemma any_call_up j f p : call t j f p ->
  call t (S (S j)) (fun n => Nat.iter (n+2) f 0) (upcost j f p).
Proof.
  intros small n z.
  via (any_pos (S j) n z).
  via (any_incs0 j 0 (vs (n+2) (c1 (c1 z)))).
  via (calls j f p small (n+2) 0 (c1 (c1 z))).
  last (any_incs 2 j (Nat.iter (n+2) f 0) z).
  all:unfold upcost,ut; lia.
Qed.
Lemma any_chain b f p : call t b f p ->
  forall k, call t (2*k+b) (tower f k) (prices f p b k).
Proof.
  intros Hbase k. induction k; [exact Hbase|].
  replace (2*S k+b) with (S (S (2*k+b))) by lia. exact (any_call_up _ _ _ IHk).
Qed.
Lemma any_call_odd k : call t (2*k+1) (Odd k) (odd_time k).
Proof. exact (any_chain _ _ _ any_base k). Qed.
End Algebra.

Section Core.
Variables (t:TM) (c h i d:State).
Hypothesis ok : common t c h i d.

Lemma scanA n l r : runs t (2*n) (CR l A (zeros (2*n) r)) (CR (ones (2*n) l) A r).
Proof.
  revert l. induction n; intros l; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  via (a00 ok l (zeros (2*n) r)).
  cbn [ones]. rewrite <- !c1_comm. last (IHn _). all:lia.
Qed.
Lemma scanC n l r : runs t (2*n) (CL (ones (2*n) l) c r) (CL l c (zeros (2*n) r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  via (c11 ok (ones (2*n) l) r).
  cbn [zeros]. rewrite <- !c0_comm. last (IHn _). all:lia.
Qed.
Lemma scanH n l r : runs t n (CL (ones n l) h r) (CL l h (zeros n r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  via (h1 ok (ones n l) r). cbn [zeros]. rewrite <- c0_comm. last (IHn _). all:lia.
Qed.
Lemma scanD n l r : runs t n (CL (ones n l) d r) (CL l d (ones n r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  via (d1 ok (ones n l) r). cbn [ones]. rewrite <- c1_comm. last (IHn _). all:lia.
Qed.
Lemma foldD n l r : runs t (n+1) (CL (ones n (c0 l)) d r) (CR (c1 l) A (ones n r)).
Proof.
  via (scanD n (c0 l) r). last (d0 ok _ _). all:reflexivity.
Qed.

Lemma inc j n z : runs t (ut n) (X j n (U z)) (X (S j) n z).
Proof.
  via (a11 ok (seg j n) z).
  via (scanC n (c1 (c0 (ones j nil))) (R z)).
  unfold R. rewrite c0_comm.
  via (c01 ok (ones j nil) (zeros (2*n) (c1 z))).
  last (scanA _ _ _). all:unfold ut; lia.
Qed.
Lemma erase n l z : runs t (n+6)
  (CR (ones n (c0 l)) A (c1 (V z)))
  (CL l i (zeros (n+2) (c1 (c1 z)))).
Proof.
  via (a100 ok _ _). via (scanH n (c0 l) _).
  rewrite <- zeros_cat. cbn [zeros]. rewrite !c0_comm. last (h0 ok l _). all:lia.
Qed.
Lemma pos j n z : runs t (2*n+j+9)
  (X (S j) n (V z))
  (CR (c1 nil) A (ones j (vs (n+2) (c1 (c1 z))))).
Proof.
  unfold X. rewrite seg_ones. via (erase (2*n+1) _ _).
  via (i1 ok (ones j nil) _).
  unfold vs. replace (2*(n+2)) with (S (2*n+1+2)) by lia.
  last (foldD j nil _). all:lia.
Qed.
Definition incs := any_incs _ inc.
Definition incs0 := any_incs0 _ inc.
Definition base := any_base _ inc pos scanA.
Definition call_up := any_call_up _ inc pos.
Definition chain := any_chain _ inc pos.
Definition call_odd := any_call_odd _ inc pos scanA.
End Core.
