From Twelve Require Export Locate.
From Beyond Require Export Results.
From Wiki Require Export Scale.

Definition target := 2^24.
Lemma roomy : 65<=target.
Proof.
 unfold target. apply Nat.le_trans with (2^7).
 - change (65<=128);lia.
 - apply Nat.pow_le_mono_r;lia.
Qed.
Lemma level2 x : FwN x (FwN x (x+1))<=Fww (x+1).
Proof.
  unfold Fww. rewrite (Nat.add_1_r x) at 2.
  exact (iter_rank _ 1 2 (x+1+1) (x+1) (rise_fast _ x Fw_fast) ltac:(lia)).
Qed.
Lemma large_lower : Fww target<result 0.
Proof. exact (surge_bound false _ (Nat.le_refl _)). Qed.
Local Opaque Fw target result total twice next omega plus.
Lemma beyond_left : 4*twice (next (omega 7))<result 1.
Proof.
 eapply Nat.le_lt_trans; [|exact (proj1 left_interval)].
 apply Nat.mul_le_mono_l. apply below_twice. apply below_next. apply below_omega.
Qed.
Lemma beyond_right : twice target<result 0.
Proof.
 eapply Nat.le_lt_trans; [apply below_twice;apply Nat.le_refl|].
 exact large_lower.
Qed.
Lemma stronger_base : exists t s,
    achieves reference t s /\ s<=t /\ 64+4*t<=Fww 64.
Proof.
  destruct reference_run as [t [y [r [z [s H]]]]].
  exists t,(score y). split; [exists y; auto|]. split;[exact s|].
  eapply Nat.le_trans; [exact (H 64 ltac:(lia))|].
  apply Nat.le_trans with (Nat.iter 9 R2 64);[apply fold8|apply nine_diag];lia.
Qed.
Lemma reach_big k t : 65<=k -> t<=Fww 64 -> FwN (k-1) t<=Fww k.
Proof.
 intros K T. pose proof (Fww_mono 64 (k-1) ltac:(lia)) as M.
 assert (U:t<=Fww (k-1)) by lia.
 replace k with (k-1+1) at 2 by lia.
 apply Nat.le_trans with (FwN (k-1) (FwN (k-1) (k-1+1))).
 - eapply (rise_mono _ Fw_fast Fw_mono (k-1)).
   eapply Nat.le_trans; [exact U|].
   apply (rise_mono _ Fw_fast Fw_mono (k-1)). lia.
 - apply level2.
Qed.
Lemma versus x : 64+4*x<=Fww 64 ->
  64+4*x<result 0 /\ plus (target-1) (64+4*x)<result 0.
Proof.
  intros Lt. split; eapply Nat.le_lt_trans; [|exact large_lower| |exact large_lower].
  - apply Nat.le_trans with (Fww 64); [exact Lt|].
    apply Fww_mono. change (64<=target);pose proof roomy;lia.
  - eapply Nat.le_trans; [apply below_plus; apply Nat.le_refl|].
    exact (reach_big target _ roomy Lt).
Qed.
Print Assumptions versus.
Print Assumptions beyond_left.
