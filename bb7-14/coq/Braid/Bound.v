From Braid Require Export Growth.

(* Bound all of Spool14, including its two turns before the first
   dynamic batch. Reuse the per-call time estimate even for value. *)
Local Opaque Fw Fww Loom.Steps.turn seed13.
Lemma fixed b : 512+32*Spool.Tables.seed<=b -> forall k,
 512+32*Nat.iter k Loom.Steps.turn Spool.Tables.seed <= Nat.iter (2*k) Fww b.
Proof.
 intros h k. pose proof (Loom.Prices.loop_bound 0 Spool.Tables.seed b h k). lia.
Qed.
Lemma first_bound :
 512+32*Spool.Tables.seed<=Nat.iter 3 Fww 7.
Proof.
 pose proof (Loom.Prices.climb 2 (Fww 7) ltac:(pose proof Weave.Bound.setup;lia)).
 pose proof (twice_big (Fww (Fww 7))). pose proof Weave.Bound.setup.
 change (512+32*descent 2<=Fww (Fww (Fww 7))). lia.
Qed.
Lemma before_bound :
 512+32*Spool.Tables.before<=rise Fww 1 7.
Proof.
 eapply Nat.le_trans;[exact (fixed _ first_bound 2)|].
 rewrite <-iter_cat. exact (iter_rank _ 1 (2*2+3) (7+1) 7 Fww_fast ltac:(lia)).
Qed.
Lemma batch_bound n k b :
 Spool.Tables.seed<=n -> k<=n+2 ->512+32*n<=b ->
 512+32*Nat.iter k Loom.Steps.turn Spool.Tables.seed<=rise Fww 1 b.
Proof.
 intros h e t. eapply Nat.le_trans;[exact (fixed b ltac:(lia) k)|].
 exact (iter_rank _ 1 (2*k) (b+1) b Fww_fast ltac:(lia)).
Qed.
Local Opaque Spool.Tables.seed Spool.Tables.count1 Spool.Tables.count2.
Lemma middle_bound :
 512+32*Spool.Tables.middle<=Nat.iter 2 (rise Fww 1) 7.
Proof.
 destruct Spool.Gap.ordered as [a [b c]]. pose proof Spool.Blank.size1.
 exact (batch_bound _ Spool.Tables.count1 _ a ltac:(lia) before_bound).
Qed.
Local Opaque Spool.Tables.middle.
Lemma last_bound w : 512+32*Spool.Tables.middle<=w -> Fww Spool.Tables.final<=rise Fww 1 w.
Proof.
 intro h. destruct Spool.Gap.ordered as [a [b c]]. pose proof Spool.Blank.size2.
 eapply Nat.le_trans;[|exact (iter_rank _ 1 (S (2*Spool.Tables.count2)) (w+1) w Fww_fast ltac:(lia))].
 pose proof (fixed w ltac:(lia) Spool.Tables.count2). fold Spool.Tables.final in H0.
 exact (Fww_mono Spool.Tables.final (Nat.iter (2*Spool.Tables.count2) Fww w) ltac:(lia)).
Qed.
Local Opaque rise.
Lemma all_prior : Spool.Tables.duration<=Nat.iter 3 (rise Fww 1) 7.
Proof.
 destruct Spool.Gap.ordered as [a [b c]]. pose proof Spool.Blank.size2.
 pose proof (time_to_rank Spool.Tables.final _ ltac:(pose proof Spool.Gap.room0;lia)
                              Spool.Results.full_bill).
 eapply Nat.le_trans;[exact H0|].
 eapply Nat.le_trans;[exact (Fww_big _)|].
 exact (last_bound _ middle_bound).
Qed.
Local Transparent rise.
Lemma next_gain n m : n+1<=m ->
 2*rise Fww 1 n+1<=rise Fww 1 m.
Proof.
 intro h. eapply Nat.le_trans;[exact (twice_big (rise Fww 1 n))|].
 eapply Nat.le_trans;[|exact (iter_rank _ 1 (S(n+1)) (m+1) m Fww_fast ltac:(lia))].
 exact (iter_mono Fww Fww_mono (S(n+1)) n m ltac:(lia)).
Qed.
Lemma step k x y : k+x<=y ->
 Nat.iter k Fww (rise Fww 1 x)<=rise Fww 1 y.
Proof.
 intro h. change (Nat.iter k Fww (Nat.iter (x+1) Fww x)<=Nat.iter (y+1) Fww y).
 rewrite <-iter_cat.
 eapply Nat.le_trans;[exact (iter_mono _ Fww_mono _ x y ltac:(lia))|].
 exact (iter_rank _ 1 (k+(x+1)) (y+1) y Fww_fast ltac:(lia)).
Qed.
Local Opaque rise Spool.Tables.duration.
Lemma double : 2*Nat.iter 2 (rise Fww 1) 7<=Nat.iter 2 (rise Fww 1) (Fw 6).
Proof.
 pose proof (next_gain 7 (Fw 6) ltac:(pose proof Loom.Growth.enough;lia)).
 pose proof (next_gain (rise Fww 1 7) (rise Fww 1 (Fw 6)) ltac:(lia)).
 change (2*rise Fww 1 (rise Fww 1 7)<=rise Fww 1 (rise Fww 1 (Fw 6))). lia.
Qed.
Lemma relative k : k<=Nat.iter 2 (rise Fww 1) 7 ->
 Nat.iter k Fww Spool.Tables.duration<=Nat.iter 3 (rise Fww 1) (Fw 6).
Proof.
 intro h. eapply Nat.le_trans;[exact (iter_mono _ Fww_mono k _ _ all_prior)|].
 exact (step k (Nat.iter 2 (rise Fww 1) 7) (Nat.iter 2 (rise Fww 1) (Fw 6)) ltac:(pose proof double;lia)).
Qed.
Print Assumptions all_prior.
Print Assumptions relative.
