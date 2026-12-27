From Flare Require Export Scale.

Local Opaque Jold Jnew Jwiki credit duration result total Fww FwN Wtwice.
Lemma margin : Fww Jold<=Fww (2*Jnew).
Proof. apply Fww_mono. pose proof high. lia. Qed.
Lemma old_left : total 1 < Fww Jold.
Proof. exact (proj2 (proj2 left_interval)). Qed.
Lemma below_fuel : Jold+1<=2*Jnew.
Proof. pose proof high. pose proof roomy. lia. Qed.
Lemma new_gap t : t<=total 1 ->
   4*FwN (2*Jnew) (64+4*t)+9 <= credit.
Proof.
  intro Ht. eapply Nat.le_trans;[|exact total_floor].
  apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
  apply extra_level.
  - pose proof roomy;lia.
  - exact (Nat.le_lt_trans _ _ _ Ht (Nat.lt_le_trans _ _ _ old_left margin)).
Qed.
Lemma gap_wiki t : t<=total 1 ->
   4*plus (2*Jwiki) (64+4*t)+9 <= credit.
Proof.
  intro Ht. eapply Nat.le_trans;[|exact (new_gap t Ht)].
  apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
  eapply Nat.le_trans;[apply below_plus;apply Nat.le_refl|].
  exact (rise_rank _ (2*Jwiki) (2*Jnew) _ Fw_fast (Nat.mul_le_mono_l _ _ 2 wiki_lower)).
Qed.
Lemma floor_wiki : 4*Wtwice (2*Jwiki+1)+9<=credit.
Proof.
  eapply Nat.le_trans;[|exact total_floor].
  apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l. apply below_twice.
  pose proof wiki_lower. lia.
Qed.
Lemma gain : total 1 < credit.
Proof.
  pose proof (new_gap (total 1) (Nat.le_refl _)).
  pose proof (FwN_big (2*Jnew) (64+4*total 1)). lia.
Qed.
Theorem flare12 :
  achieves surgeRN (total 0) (result 0) /\
  achieves surgeN (total 1) (result 1) /\
  achieves flare duration credit /\
  result 0 < result 1 /\ total 0 < total 1 /\ result 1 < total 1 /\
  total 1 < credit /\ credit+53 <= duration /\
  4*Fww (2*Jnew+1)+9<=credit /\
  4*Wtwice (2*Jwiki+1)+9<=credit /\
  (forall t, t<=total 1 -> 4*FwN (2*Jnew) (64+4*t)+9<=credit) /\
  (forall t, t<=total 1 -> 4*plus (2*Jwiki) (64+4*t)+9<=credit) /\
  (forall t s, achieves reference t s -> t < total 1 /\ s<=t /\
      4*plus (2*Jwiki) (64+4*t)+9<=credit).
Proof.
  destruct twelve as [t [s [_ [r [l [_ [_ [_ [_ [_ [hr [_ [hl ht]]]]]]]]]]]]].
  split; [exact r|]. split; [exact l|]. split; [exact blank_run|].
  split; [exact hr|]. split; [exact ht|]. split; [exact hl|].
  split; [exact gain|]. split; [exact extra|].
  split; [exact total_floor|]. split; [exact floor_wiki|].
  split; [exact new_gap|]. split; [exact gap_wiki|].
  intros b z H. destruct (strict b z H) as [hs [_ [_ [_ hb]]]].
  split; [exact hb|]. split; [exact hs|]. apply gap_wiki. exact (Nat.lt_le_incl _ _ hb).
Qed.

Check flare12.
Print Assumptions flare12.
Print Assumptions gap_wiki.
