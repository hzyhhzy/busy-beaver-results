From Cascade Require Export Gap.

Local Opaque quantity Fww batch duration.
Lemma bound_aux b : 256+16*seed<=b -> duration<=rise Fww 2 b.
Proof.
 intro h. pose proof big_seed.
 assert (e:S quantity<=b+1) by (pose proof lot;lia).
 pose proof (b_iter quantity 7 b ltac:(lia)) as g. fold final in g.
 eapply Nat.le_trans;[|exact (iter_rank _ 1 _ _ b (rise_fast Fww 1 Fww_fast) e)].
 eapply Nat.le_trans;[exact small_time|].
 eapply Nat.le_trans;[|exact (rise_rank Fww 0 1 (Nat.iter quantity (rise Fww 1) b) Fww_fast ltac:(lia))].
 exact (Fww_mono final (Nat.iter quantity (rise Fww 1) b) ltac:(lia)).
Qed.
Lemma first_limit : duration<=rise Fww 2 (rise Fww 1 (Fww 7)).
Proof. apply bound_aux. exact (ready 1). Qed.
Lemma first_two : rise Fww 1 (Fww 7)<=rise Fww 2 (rise Fww 2 7).
Proof.
 eapply Nat.le_trans;[|exact (rise_rank Fww 1 2 (rise Fww 2 7) Fww_fast ltac:(lia))].
 exact (rise_mono _ Fww_fast Fww_mono 1 _ _ (rise_rank Fww 0 2 7 Fww_fast ltac:(lia))).
Qed.
Lemma bound : duration<=rise Fww 3 7.
Proof.
 eapply Nat.le_trans;[exact first_limit|].
 eapply Nat.le_trans;[|exact (iter_rank _ _ 3 (7+1) 7 (rise_fast Fww 2 Fww_fast) ltac:(lia))].
 exact (rise_mono _ Fww_fast Fww_mono 2 _ _ first_two).
Qed.
Print Assumptions first_limit.
Print Assumptions bound.
