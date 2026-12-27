From Beyond Require Export Thirteen.
Local Opaque W.

Definition inc13 := (rk*rm-1)%Z.
Definition entry13 p k d t := yk p k (c0 (pairs d t)).

Lemma skip2 p u t :
  fees code13 Fw 3 (yy p u (c0 (pairs 2 t))) (yy p (W p (u+2)+2) t).
Proof.
  assert (hs : fees code13 Fw 1 (yy p u (c0 (pairs 2 t)))
                              (xx p (S (S (S u))) (c0 t))).
  { apply scan_fw. eapply pay_scan; [apply two13|rewrite score_y; intros; nia]. }
  thenfee hs. replace (u+2) with (S (S u)) by lia.
  endfee (to_y false p _ _).
Qed.
Lemma split13 p m t :
  fees code13 Fw 3 (yy (S p) (2*m+3) (pairs 1 t))
    (yy p (W p 3+2) (pairs m (c0 t))).
Proof.
  assert (hs : fees code13 Fw 1 (yy (S p) (2*m+3) (pairs 1 t)) (xx p 4 (c0 (pairs m (c0 t))))).
  { apply scan_fw. eapply pay_scan; [apply odd13|rewrite score_y; intros; nia]. }
  thenfee hs. endfee (to_y false p 3 _).
Qed.

Lemma triple p k t : 6<=p -> exists q h,
  p+3<=q /\ zn q≈(zn p+inc13)%Z /\ fastk h /\
  fees code13 V1 2 (yk p k (c0 (pairs 3 t))) (yk q h (c0 t)).
Proof.
  destruct p; intro Hp; [lia|].
  destruct (wm2 (S p) (S k) ltac:(lia)) as [m [Em [Lm Cm]]].
  destruct (wk3 p ltac:(lia)) as [s [Es Ks]].
  destruct (consume false m p s (c0 t) ltac:(lia) Ks) as [q [h [Lq [Cq [Kh E]]]]].
  exists q,h. split; [lia|]. split.
  - eapply chain; [exact Cq|]. eapply chain;
      [apply sumc; [apply same|apply prodc; [apply same|exact Cm]]|].
    unfold inc13. zrew. algebra.
  - split; [assumption|].
    assert (pre:fees code13 V1 1 (yk (S p) k (c0 (pairs 3 t))) (yk p s (pairs m (c0 t)))).
    { apply (pay01 _ 6); [|intros;lia].
      thenfee (skip2 (S p) (2*k+2) (pairs 1 t)).
      replace (2*k+2+2) with (2*S k+2) by lia. rewrite Em.
      replace (2*m+1+2) with (2*m+3) by lia. unfold yk. rewrite <- Es.
      endfee (split13 p m t). }
    thenfee pre. endfee E.
Qed.
Local Opaque inc13.
Lemma triples a p k r t : 6<=p -> fastk k -> exists q h,
  p+3*a<=q /\ zn q≈(zn p+inc13*zn a)%Z /\ fastk h /\
  fees code13 V1 (2*a) (entry13 p k (3*a+r) t) (entry13 q h r t).
Proof.
  revert p k. induction a as [|a IH]; intros p k Hp Hk.
  - exists p,k. split; [lia|]. split; [rewrite Nat2Z.inj_0,Z.mul_0_r,Z.add_0_r;apply same|]. split; [assumption|apply fees_nil].
  - destruct (triple p k (pairs (3*a+r) t) Hp) as [b [s [Lb [Cb [Ks pre]]]]].
    destruct (IH b s ltac:(lia) Ks) as [q [h [Lq [Cq [Kh post]]]]].
    exists q,h. split; [lia|]. split.
    + eapply chain; [exact Cq|]. eapply chain; [apply sumc; [exact Cb|apply same]|].
      zrew;algebra.
    + split; [assumption|]. replace (3*S a+r) with (S (S (S (3*a+r)))) by lia.
      thenfee pre. endfee post. all:fold Nat.add; lia.
Qed.

(* Every restart fixes p and k anew. *)
Definition start13 p k d b tail := entry13 p k d (c0 (box b tail)).
Lemma from13 z : exists p k, 6<=p /\ zn p≈(6+rk)%Z /\ fastk k /\
   fees code13 Fw 5 (launch13 z) (yk p k (c0 z)).
Proof.
  destruct (wk3 6 ltac:(lia)) as [s [Es [Ls Cs]]].
  destruct (wk1 5 ltac:(lia)) as [h [Eh Kh]].
  exists (6+s),h. split; [lia|]. split; [rewrite Nat2Z.inj_add; apply sumc; [apply same|exact Cs]|].
  split; [assumption|]. thenfee (to_y false 6 3 (pairs 1 (c0 z))).
  rewrite Es. endfee (one_mark false 5 s h (c0 z) Eh).
Qed.
Lemma reset13 p k t : 5<=p -> exists q h, 6<=q /\ zn q≈(6+rk)%Z /\ fastk h /\
  fees code13 V1 1 (yk p k (c0 (c0 t))) (start13 q h (p-5) k t).
Proof.
  intro Hp. destruct (from13 (pairs (p-5) (c0 (box k t)))) as [q [h [Lq [Cq [Kh post]]]]].
  exists q,h. split; [assumption|]. split; [assumption|]. split; [assumption|].
  apply (pay01 _ 6); [|intros;lia].
  assert (pre:fees code13 Fw 1 (yk p k (c0 (c0 t))) (launch13 (pairs (p-5) (c0 (box k t))))).
  { apply scan_fw. eapply pay_scan; [apply reload13;assumption|]. unfold yk; rewrite score_y; intros; nia. }
  thenfee pre. endfee post.
Qed.
Print Assumptions triples.
Print Assumptions reset13.
