From Twelve Require Export Cycles.
Local Opaque W.

Lemma reduce_order h n a : h<=6 ->
  exists m, 128+107*(2^h*(2*n+1))+256*a = 2^h*(2*m+1).
Proof.
  intros Hh. exists (2^(6-h)*(1+2*a)+107*n+53).
  pose proof (Nat.pow_add_r 2 h (6-h)) as H.
  replace (h+(6-h)) with 6 in H by lia. change (2^6) with 64 in H.
  replace (2^h*(2*(2^(6-h)*(1+2*a)+107*n+53)+1))
    with (2*(2^h*2^(6-h))*(1+2*a)+107*(2^h*(2*n+1))) by ring.
  rewrite <- H. ring.
Qed.
Theorem rounds s h : W 4 1 = 2*s -> good s -> h<=7 ->
  forall n, exists y, state y = Z /\
       fees old R2 (S h) (phasein 7 s (2^h*(2*n+1))) y.
Proof.
  intros E G. induction h as [|h IH]; intros Hh n.
  - rewrite Nat.pow_0_r,Nat.mul_1_l. exact (odd_round s n G).
  - replace (2^S h*(2*n+1)) with (2*(2^h*(2*n+1))) by (rewrite Nat.pow_succ_r'; ring).
    destruct (even_round s (2^h*(2*n+1)) E G) as [a pre].
    destruct (reduce_order h n a ltac:(lia)) as [m Hm]. rewrite Hm in pre.
    destruct (IH ltac:(lia) m) as [y [Zy post]].
    exists y. split; [assumption|]. thenfee pre. endfee post.
Qed.

Lemma initial s : W 4 1 = 2*s ->
  fees old V 2 (blank G) (phasein 7 s (7+s)).
Proof.
  intro E. assert (prefix: fees old Fw 1 (blank G) (xx 4 2 (pairs 3 nil))).
  { apply scan_fw. eapply pay_scan; [exact boot|intros; nia]. }
  assert (to0 : fees old V 1 (blank G) (phasein 7 s 0)).
  { apply (payV 3); [|intros; lia]. thenfee prefix. endfee (launch 4 s 3 nil E). }
  thenfee to0. endfee (refill 7 s s E).
Qed.
Theorem old_run : exists y, state y = Z /\
  pays old (fun n => Nat.iter 8 R2 (Nat.iter 2 V n)) (blank G) y.
Proof.
  destruct (param_K 4 ltac:(lia)) as [a Ea].
  assert (Gd:good (121+256*a)) by (exists a; reflexivity).
  pose proof (initial _ Ea) as prefix.
  destruct (rounds _ 7 Ea Gd ltac:(lia) a) as [y [Zy r]].
  replace (2^7*(2*a+1)) with (7+(121+256*a)) in r by (change (2^7) with 128; lia).
  exists y. split; [assumption|].
  exact (join_fee old _ _ _ _ _ (iter_mono _ (rise_mono _ Fw_fast Fw_mono 2) 8) prefix r).
Qed.

Lemma fold8 b : 8<=b ->
  Nat.iter 8 R2 (Nat.iter 2 V b) <= Nat.iter 9 R2 b.
Proof.
  intro Hb. rewrite <- (iter_shift R2 8 b) || idtac.
  change (Nat.iter 8 R2 (Nat.iter 2 V b) <= Nat.iter 8 R2 (R2 b)).
  apply iter_mono; [exact (rise_mono _ Fw_fast Fw_mono 2)|].
  change (Nat.iter 2 V b <= Nat.iter (b+1) V b).
  apply (iter_rank _ 1); [exact (rise_fast _ 1 Fw_fast)|lia].
Qed.
Lemma nine_diag b : 8<=b -> Nat.iter 9 R2 b <= Fww b.
Proof.
  intro Hb. eapply Nat.le_trans with (m:=FwN 3 b).
  - change (Nat.iter 9 R2 b <= Nat.iter (b+1) R2 b).
    apply (iter_rank _ 1); [exact (rise_fast _ 2 Fw_fast)|lia].
  - exact (rise_rank Fw 3 b b Fw_fast ltac:(lia)).
Qed.

Definition ceiling b := Nat.iter 8 R2 (Nat.iter 2 V b).
Theorem reference_run : exists t y, runs reference t (blank A) y /\ state y = Z /\
    score y <= t /\ (forall b,64<=b -> b+4*t<=ceiling b).
Proof.
  destruct old_run as [y [Zy [t [run bound]]]].
  exists t,(translate swap false y).
  split; [exact (trans_run old_code run)|].
  split; [cbn [translate state]; rewrite Zy; reflexivity|].
  split.
  - rewrite trans_score. exact (time_score run).
  - intros b Hb. apply bound. exact Hb.
Qed.
Theorem reference_bound : exists t y, runs reference t (blank A) y /\ state y = Z /\
  score y <= t /\ t < ceiling 64 /\ ceiling 64 <= Nat.iter 9 R2 64 /\ Nat.iter 9 R2 64 <= Fww 64.
Proof.
  destruct reference_run as [t [y [run [Zy [s bound]]]]].
  exists t,y. split; [assumption|]. split; [assumption|]. split; [assumption|].
  split; [eapply Nat.lt_le_trans; [|exact (bound 64 ltac:(lia))]; lia|].
  split; [apply fold8|apply nine_diag]; lia.
Qed.
Print Assumptions rounds.
Print Assumptions old_run.
Print Assumptions reference_bound.
