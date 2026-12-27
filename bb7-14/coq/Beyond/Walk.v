From Beyond Require Export Residues.
Local Opaque W.

Lemma pay01 t n x y : fees t Fw n x y ->
  (forall b,4*score x+64<=b -> n<=b+1) -> fees t V1 1 x y.
Proof. intros E H. exact (raise_one t Fw 0 n x y Fw_fast E H). Qed.
Lemma pay12 t n x y : fees t V1 n x y ->
  (forall b,4*score x+64<=b -> n<=b+1) -> fees t V2 1 x y.
Proof. intros E H. exact (raise_one t Fw 1 n x y Fw_fast E H). Qed.
Lemma pay23 t n x y : fees t V2 n x y ->
  (forall b,4*score x+64<=b -> n<=b+1) -> fees t V3 1 x y.
Proof. intros E H. exact (raise_one t Fw 2 n x y Fw_fast E H). Qed.

Lemma walk w j p k z : 5<=p -> fastk k -> exists q h,
  p+2*j<=q /\ zn q ≈ (zn p+rk*zn j)%Z /\ fastk h /\
  fees (wide w) Fw (3*j) (yk p k (pairs j z)) (yk q h z).
Proof.
  revert p k. induction j as [|j IH]; intros p k Hp Hk.
  - exists p,k. split; [lia|]. split; [zrew; algebra|]. split; [assumption|apply fees_nil].
  - destruct p; [lia|].
    destruct (wk1 p ltac:(lia)) as [s [Es Ks]].
    destruct (IH (S p+k) s ltac:(lia) Ks) as [q [h [Le [Eq [Kh E]]]]].
    exists q,h. destruct Hk as [Lk Ck]. split; [lia|]. split.
    + eapply chain; [exact Eq|]. zrew.
      eapply chain; [apply sumc; [apply sumc; [apply same|exact Ck]|apply same]|algebra].
    + split; [assumption|]. thenfee (one_mark w p k s (pairs j z) Es).
      endfee E. all:fold Nat.add; lia.
Qed.
Lemma consume w j p k z : 5<=p -> fastk k -> exists q h,
  p+2*j<=q /\ zn q ≈ (zn p+rk*zn j)%Z /\ fastk h /\
  fees (wide w) V1 1 (yk p k (pairs j z)) (yk q h z).
Proof.
  intros Hp Hk. destruct (walk w j p k z Hp Hk) as [q [h [Lq [Eq [Kh E]]]]].
  exists q,h. split; [assumption|]. split; [assumption|]. split; [assumption|].
  eapply pay01; [exact E|]. unfold yk; rewrite score_y,score_pairs; intros; lia.
Qed.
Lemma single w p k t : 5<=p -> fastk k -> exists h, fastk h /\
  fees (wide w) Fw 3 (yk p k (c1 t)) (cc (p+k) (2*h) t).
Proof.
  destruct p; intros Hp Hk; [lia|].
  destruct (wk1 p ltac:(lia)) as [s [Es Ks]].
  exists s; split; [exact Ks|]. rewrite <- Es. apply last_mark.
Qed.
Lemma no_pairs w p u t :
  fees (wide w) Fw 1 (cc p u (c0 t)) (yy p (u+2) t).
Proof. pose proof (grow w p u 0 t) as E. rewrite Nat.add_0_r in E. exact E. Qed.
Lemma to_y w p b t :
  fees (wide w) Fw 2 (xx p (S b) (c0 t)) (yy p (W p b+2) t).
Proof. thenfee (call w p b _). endfee (no_pairs w _ _ _). Qed.
Lemma above_diag f n b : n<=b+1 -> f<b -> Nat.iter n (FwN f) b<=Fww b.
Proof.
  intros Hn Hf. eapply Nat.le_trans with (m:=FwN (S f) b).
  - apply (iter_rank _ 1); [apply rise_fast; exact Fw_fast|assumption].
  - apply rise_rank; [exact Fw_fast|assumption].
Qed.
Print Assumptions consume.
Print Assumptions single.
