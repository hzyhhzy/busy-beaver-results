From Beyond Require Export Fourteen.
Local Opaque W rk rm.

Definition deck p k z := cc p (2*k) (c1 z).
Definition oddY p m := yy p (2*m+3).
Definition delta := (rk*(rm+1)-1)%Z.
Definition gain := ((rk+3)*delta+2*rk)%Z.

Lemma after01 p u t : fees code14 Fw 2 (yy p u (c0 (c1 t))) (cc p (W p u) t).
Proof.
  assert (pre : fees code14 Fw 1 (yy p u (c0 (c1 t))) (xx p (S u) t)).
  { apply scan_fw. eapply pay_scan; [apply short14|rewrite score_y;intros;nia]. }
  thenfee pre. endfee (call true p u t).
Qed.
Lemma begin6 p k t : 7<=p -> exists m, fastm m /\
  fees code14 V1 1 (deck p k (zeros 6 t)) (oddY p m (crop (S k) t)).
Proof.
  intro Hp. destruct (wm0 p ltac:(lia)) as [m [Em Mv]].
  exists m. split; [assumption|].
  assert (he:fees code14 Fw 1 (yk (S p) k (zeros 4 t)) (xx p 1 (c0 (crop (S k) t)))).
  { apply scan_fw. eapply pay_scan; [apply even14|]. unfold yk; rewrite score_y; intros;nia. }
  apply (pay01 _ 4); [|intros;lia]. thenfee (grow true p (2*k) 1 (zeros 4 t)).
  rewrite Nat.add_1_r. thenfee he.
  pose proof (to_y true p 0 (crop (S k) t)) as ret. rewrite Em in ret.
  replace (2*m+1+2) with (2*m+3) in ret by lia. endfee ret.
Qed.
Lemma batch14 p m t : 7<=p -> fastm m -> exists q h,
  p<=q /\ zn q≈(zn p+delta)%Z /\ fastk h /\
  fees code14 V1 2 (oddY p m (c1 t)) (yk q h t).
Proof.
  destruct p; intros Hp [Lm Cm]; [lia|].
  destruct (wk1 p ltac:(lia)) as [s [Es Ks]].
  destruct (consume true (S m) p s t ltac:(lia) Ks) as [q [h [Lq [Cq [Kh cost]]]]].
  exists q,h. split; [lia|]. split.
  - eapply chain; [exact Cq|]. zrew.
    eapply chain; [apply sumc; [apply same|apply prodc; [apply same|apply sumc; [exact Cm|apply same]]]|].
    unfold delta;algebra.
  - split; [assumption|].
    assert (pre:fees code14 V1 1 (oddY (S p) m (c1 t)) (yk p s (pairs (S m) t))).
    { apply (pay01 _ 3); [|intros;lia].
      assert (sp:fees code14 Fw 1 (oddY (S p) m (c1 t)) (xx p 2 (c0 (pairs (S m) t)))).
      { apply scan_fw. eapply pay_scan; [apply split14|]. unfold oddY;rewrite score_y;intros;nia. }
      thenfee sp. unfold yk. rewrite <- Es. endfee (to_y true p 1 _). }
    thenfee pre. endfee cost.
Qed.
Lemma again14 p k t : 7<=p -> exists m, fastm m /\
  fees code14 V1 1 (yk p k (c0 (c1 (c0 t)))) (oddY p m t).
Proof.
  intro Hp. destruct (wm2 p k ltac:(lia)) as [m [Em Mv]].
  exists m. split; [assumption|].
  apply (pay01 _ 3); [|intros;lia]. thenfee (after01 p (2*k+2) (c0 t)).
  rewrite Em. unfold oddY. replace (2*m+3) with (2*m+1+2) by lia.
  endfee (no_pairs true p _ _).
Qed.

Local Opaque delta.
Lemma batches14 i p m t : 7<=p -> fastm m -> exists q h,
  p<=q /\ zn q≈(zn p+delta*zn (S i)+rk)%Z /\ fastk h /\
  fees code14 V1 (3*S i) (oddY p m (crop (2*i) t)) (deck q h t).
Proof.
  revert p m. induction i as [|i IH]; intros p m Hp Mv.
  - destruct (batch14 p m (ones 2 t) Hp Mv) as [q [h [Lq [Cq [Kh pre]]]]].
    destruct (single true q h (c1 t) ltac:(lia) Kh) as [s [Ks cost]].
    exists (q+h),s. split; [lia|]. split.
    + rewrite Nat2Z.inj_add. eapply chain; [apply sumc; [exact Cq|exact (proj2 Kh)]|].
      change (zn 1) with 1%Z. algebra.
    + split; [assumption|]. thenfee pre. endfee (pay01 _ _ _ _ cost ltac:(intros;lia)).
  - destruct (batch14 p m (c0 (crop (S (2*i)) t)) Hp Mv) as [b [s [Lb [Cb [Ks pre]]]]].
    destruct (again14 b s (crop (2*i) t) ltac:(lia)) as [v [Mv' mid]].
    destruct (IH b v ltac:(lia) Mv') as [q [h [Lq [Cq [Kh post]]]]].
    exists q,h. split; [lia|]. split.
    + eapply chain; [exact Cq|].
      eapply chain; [apply sumc; [apply sumc; [exact Cb|apply same]|apply same]|].
      zrew; algebra.
    + split; [assumption|]. replace (2*S i) with (S (S (2*i))) by lia.
      thenfee pre. thenfee mid. endfee post. all:fold Nat.add;lia.
Qed.
Lemma six p k t : 7<=p -> fastk k -> exists q h,
  p<=q /\ (2*zn q)%Z≈(2*zn p+gain)%Z /\ fastk h /\
  fees code14 V2 1 (deck p k (zeros 6 t)) (deck q h t).
Proof.
  intros Hp Kk. destruct (begin6 p k t Hp) as [m [Mv pre]].
  destruct (wkodd k Kk) as [i Hi].
  destruct (batches14 (S i) p m t Hp Mv) as [q [h [Lq [Cq [Kh post]]]]].
  exists q,h. split; [assumption|]. split.
  - eapply chain; [apply prodc; [apply same|exact Cq]|].
    unfold gain. refine (chain _ _ _ _ (sumc _ _ _ _ (same _)
      (sumc _ _ _ _ (prodc _ _ _ _ (sumc _ _ _ _ (proj2 Kk) (same 3%Z)) (same delta)) (same _)))).
    rewrite Hi. zrew. algebra.
  - split; [assumption|]. apply (pay12 _ (1+3*S (S i))).
    + thenfee pre. replace (S k) with (2*S i) by lia. endfee post.
    + unfold deck. rewrite score_c. intros;lia.
Qed.
Local Opaque gain.
Lemma sixes a p k r t : 7<=p -> fastk k -> exists q h,
  p<=q /\ (2*zn q)%Z≈(2*zn p+gain*zn a)%Z /\ fastk h /\
  fees code14 V2 a (deck p k (zeros (6*a+r) t)) (deck q h (zeros r t)).
Proof.
  revert p k. induction a as [|a IH]; intros p k Hp Kk.
  - exists p,k. split; [lia|]. split; [change (zn 0) with 0%Z;algebra|].
    split; [assumption|apply fees_nil].
  - destruct (six p k (zeros (6*a+r) t) Hp Kk) as [b [s [Lb [Cb [Ks pre]]]]].
    destruct (IH b s ltac:(lia) Ks) as [q [h [Lq [Cq [Kh post]]]]].
    exists q,h. split; [lia|]. split.
    + eapply chain; [exact Cq|]. eapply chain; [apply sumc; [exact Cb|apply same]|].
      zrew; algebra.
    + split; [assumption|]. replace (6*S a+r) with (6+(6*a+r)) by lia.
      rewrite <- zeros_cat. thenfee pre. endfee post.
Qed.
Print Assumptions batches14.
Print Assumptions six.
Print Assumptions sixes.
