From Eleven Require Export Rounds Lower.

Lemma composed t f g n x y z : mono g ->
    fees t f n x y -> fees t g 2 y z -> pays t
    (fun b=>g(g(Nat.iter n f b))) x z.
Proof. intros Hg E F. exact (join_fee t _ _ x y z (iter_mono _ Hg 2) E F). Qed.
Lemma old_cost : exists a c, pays c4
    (fun b => V2 (V2 (Nat.iter 2579 Fw b))) (blank J) (done a c).
Proof.
  destruct startup as [n [p [b Hs]]].
  destruct (after_start n p b) as [a [c Ha]].
  exists a,c. eapply composed.
  -  apply rise_mono; [exact Fw_fast|exact Fw_mono].
  - exact Hs.
  - exact Ha.
Qed.
Local Opaque Fw.
Lemma old_upper : exists t endpt,
    runs listed t (blank A) endpt /\ state endpt=Z /\
    64+4*t <= bound 2579.
Proof.
  destruct old_cost as [a [c [t [path cost]]]].
  exists t,(translate c4Map false (done a c)).
  split; [exact (trans_run c4_ok path)|]. split; [reflexivity|].
  exact (cost 64 (Nat.le_refl 64)).
Qed.

Lemma m1 : mono V1.
Proof. apply rise_mono; [exact Fw_fast|exact Fw_mono]. Qed.
Lemma m2 : mono V2.
Proof. apply rise_mono; [exact Fw_fast|exact Fw_mono]. Qed.
Lemma bound_mono : mono bound.
Proof.
  intros x y H. apply m2. apply m2. apply (iter_rank Fw 1); [exact Fw_fast|assumption].
Qed.
Lemma more_fuel : bound 2579<=bound boost.
Proof. apply bound_mono. eapply Nat.le_trans;[|apply boost_size]. lia. Qed.

Local Opaque finish_time finish_value.
Lemma coins_lt_clock h : score (Gates.terminal h) < total_time.
Proof.
  unfold Gates.terminal. rewrite trans_score.
  pose proof (time_score (last_r h 4 0 zero_ok ltac:(discriminate))) as Le.
  change (score (final outcome) <= 9+finish_time 4 0) in Le.
  unfold total_time. apply Nat.le_lt_trans with (9+finish_time 4 0).
  - exact Le.
  - exact (proj1 (Nat.add_lt_mono_r 9 41 _) ltac:(lia)).
Qed.
Print Assumptions old_upper.
Print Assumptions coins_lt_clock.
