From Weave Require Export Gap.

Lemma odd_cost i :
   covers (Fin (i+3)) i (down add2 add3 i) (tails 1 add2 ot one_fee i).
Proof.
  assert (b: covers (Fin 3) 0 add2 ot).
  { intros n x hx. eapply Nat.le_trans;[|apply quick;lia]. unfold ot,add2. nia. }
  assert (c: covers (Fin 3) 0 add3 one_fee).
  { intros n x hx. eapply Nat.le_trans; [|apply quick;lia]. unfold one_fee,add3. nia. }
  exact (proj2 (families 1 add2 ot add3 one_fee S 3 ltac:(lia) succ_fast
                (fun j x=>fin_big (j+3) x ltac:(lia)) b c i)).
Qed.

Lemma zero_cost : covers Fw 0 diag3 base_fee.
Proof.
  intros n b hb.
  assert (h: 2*b+1 <= Fin (S n+3) b) by (apply fin_big;lia).
  pose proof (odd_cost (S n) 0 (Fin (S n+3) b) ltac:(lia)) as lo.
  eapply Nat.le_trans; [|exact (rise_rank S (S (S n+3)) b b succ_fast ltac:(lia))].
  eapply Nat.le_trans; [|exact (iter_rank _ 1 2 (b+1) b
                   (rise_fast _ (S n+3) succ_fast) ltac:(lia))].
  change (b+base_fee n+16*diag3 n<=Fin (S n+3) (Fin (S n+3) b)).
  unfold base_fee,diag3.
  pose proof (quick b ltac:(lia)).
  pose proof (rise_rank S 3 (S n+3) b succ_fast ltac:(lia)).
  unfold Fin in *. nia.
Qed.
Print Assumptions zero_cost.


Lemma core_cost i :
 covers (FwN i) i (tower diag3 i) (prices diag3 base_fee 0 i) /\
 covers (FwN i) i (down diag3 idle i) (tails 0 diag3 base_fee (fun _=>0) i).
Proof.
 pose proof (families 0 diag3 base_fee idle (fun _=>0) Fw 0
    ltac:(lia) Fw_fast (fun j=>FwN_big (j+0)) zero_cost none_cost i).
 rewrite Nat.add_0_r in H. exact H.
Qed.
Local Opaque Fw Fww diag3 base_fee.
Lemma ret_bound i b : 64+16*i<=b -> b+16*ret i<=Fww (Fww b).
Proof.
 intro h. destruct (core_cost i) as [p q].
 pose proof (p 0 b ltac:(lia)).
 pose proof (rise_rank Fw i b b Fw_fast ltac:(lia)) as g.
 change (FwN i b<=Fww b) in g.
 pose proof (q (tower diag3 i 0) (Fww b) ltac:(lia)).
 pose proof (rise_rank Fw i (Fww b) (Fww b) Fw_fast ltac:(lia)) as r.
 change (FwN i (Fww b)<=Fww (Fww b)) in r. unfold ret. lia.
Qed.
Lemma turn_bound n b : 96+16*n<=b -> b+16*turn n<=Fww (Fww b).
Proof. intro h. exact (ret_bound (n+2) b ltac:(lia)). Qed.
Local Opaque turn.
Lemma turn_iter k n b : 96+16*n<=b ->
  96+16*Nat.iter k turn n<=Nat.iter (2*k) Fww b.
Proof.
 intro h. induction k;[exact h|].
 pose proof (turn_bound _ _ IHk).
 replace (2*S k) with (S(S(2*k))) by lia.
 change (96+16*turn (Nat.iter k turn n)<=Fww (Fww (Nat.iter (2*k) Fww b))). lia.
Qed.
Lemma batch_bound n b : 256+16*n<=b -> 256+16*batch n<=rise Fww 1 b.
Proof.
 intro h. pose proof (turn_iter (n+2) 7 b ltac:(lia)).
 pose proof (twice_big (Nat.iter (2*(n+2)) Fww b)).
 pose proof (iter_fast _ _ (2*(n+2)) b Fww_fast).
 eapply Nat.le_trans;[|exact (iter_rank _ 1 (S (2*(n+2))) (b+1) b Fww_fast ltac:(lia))].
 change (256+16*Nat.iter (n+2) turn 7<=Fww (Nat.iter (2*(n+2)) Fww b)). lia.
Qed.
Local Opaque batch rise.
Lemma b_iter k n b : 256+16*n<=b ->
 256+16*Nat.iter k batch n<=Nat.iter k (rise Fww 1) b.
Proof.
 intro h. induction k;[assumption|exact (batch_bound _ _ IHk)].
Qed.
Lemma setup : 1024<=Fww 7.
Proof. pose proof enough. pose proof (Fw_mono 6 7 ltac:(lia)). pose proof (Fww_big 7). lia. Qed.
Lemma ready k : 256+16*Nat.iter k batch 7<=Nat.iter k (rise Fww 1) (Fww 7).
Proof. exact (b_iter k 7 (Fww 7) ltac:(pose proof setup;lia)). Qed.
Local Transparent rise.
Lemma last_bound n b : 256+16*n<=b ->
 Fww (turn n)<=rise Fww 1 b.
Proof.
 intro h. pose proof (turn_bound n b ltac:(lia)).
 eapply Nat.le_trans;[|exact (iter_rank _ 1 3 (b+1) b Fww_fast ltac:(lia))].
 exact (Fww_mono (turn n) (Fww (Fww b)) ltac:(lia)).
Qed.
Local Opaque rise.
Lemma top_bound : duration<=Nat.iter 9 (rise Fww 1) (Fww 7).
Proof.
 pose proof (ready 8) as h. fold before in h.
 pose proof (four before) as q. fold final in q.
 pose proof (iter_fast _ _ 8 7 fast_batch2). fold before in H.
 eapply Nat.le_trans;[exact (time_to_rank final duration ltac:(lia) full_bill)|].
 eapply Nat.le_trans;[exact (Fww_big final)|].
 exact (last_bound _ _ h).
Qed.
Local Transparent rise.
Lemma bound : duration<=rise Fww 2 (Fww 7).
Proof.
 eapply Nat.le_trans;[exact top_bound|]. 
 exact (iter_rank _ 1 9 (Fww 7+1) (Fww 7)
            (rise_fast Fww 1 Fww_fast) ltac:(pose proof setup;lia)).
Qed.
Print Assumptions batch_bound.
Print Assumptions top_bound.
Print Assumptions bound.
