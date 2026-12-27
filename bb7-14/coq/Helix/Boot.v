From Higher Require Import Core.
From Wide Require Export Results Gap.
From Flare Require Export Results.
From Helix Require Export Switch.

Definition v_zero n := 4*n+8+wait_odd n.
Definition idle (n:nat):=n.
Definition fee i d:=tails diag v_zero (fun n=>4*n+d) (index i) 0.
Definition at_level i w:=X (2*index i) 0 (R w).
Definition duration:=153+(fee 0 33+(fee 1 127+(fee 2 87+(fee 3 33+fee 4 71)))).
Definition points:=2*level 4+7.
Lemma no_guard : closed free diag.
Proof. exact (fun _ _=>Logic.I). Qed.
Lemma call_zero : vpath free 0 diag v_zero.
Proof.
 intros n z _. exact (cat (gate_v n z) (odd_call n z)).
Qed.
Lemma equiv i : down diag idle (index i) 0=level i.
Proof. rewrite at_index. reflexivity. Qed.
Lemma general i d w goal : (forall n,runs body (4*n+d) (X 0 n (R w)) (goal n)) ->
 runs body (fee i d) (at_level i w) (goal (level i)).
Proof.
 intro h. unfold at_level. rewrite <-(Nat.add_0_r (2*index i)),<-equiv.
 exact (run_r free diag v_zero 0 Logic.I no_guard call_zero
      idle (fun n=>4*n+d) w goal (fun n _=>h n) (index i) 0 Logic.I).
Qed.
Lemma next_mark i w : mark (level i) w=at_level (S i) w.
Proof. unfold mark,at_level. rewrite at_next. reflexivity. Qed.
Local Opaque diag index level fee.
Lemma call0 : runs body (fee 0 33) (at_level 0 word0) (at_level 1 word1).
Proof. rewrite <- (next_mark 0 word1). exact (general 0 _ _ (fun n=>mark n word1) step0). Qed.
Lemma call1 : runs body (fee 1 127) (at_level 1 word1) (at_level 2 word2).
Proof. rewrite <- (next_mark 1 word2). exact (general 1 _ _ (fun n=>mark n word2) step1). Qed.
Lemma call2 : runs body (fee 2 87) (at_level 2 word2) (at_level 3 word3).
Proof. rewrite <- (next_mark 2 word3). exact (general 2 _ _ (fun n=>mark n word3) step2). Qed.
Lemma call3 : runs body (fee 3 33) (at_level 3 word3) (at_level 4 word4).
Proof. rewrite <- (next_mark 3 word4). exact (general 3 _ _ (fun n=>mark n word4) step3). Qed.
Lemma call4 : runs body (fee 4 71) (at_level 4 word4) (stop (level 4)).
Proof. exact (general 4 _ _ stop step4). Qed.

Definition all_calls:=cat call0 (cat call1 (cat call2 (cat call3 call4))).
Lemma start : runs body 153 (blank J) (at_level 0 word0).
Proof. unfold at_level. rewrite idx_zero. exact init. Qed.
Lemma complete : runs body duration (blank J) (stop (level 4)).
Proof. exact (cat start all_calls). Qed.
Local Opaque duration.
Theorem blank12 : achieves standard duration points.
Proof.
 exists (translate rename false (stop (level 4))).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+144<=duration.
Proof.
 pose proof (time_score all_calls) as h. rewrite score_of in h.
 change (2*level 4+7<=9+(fee 0 33+(fee 1 127+(fee 2 87+(fee 3 33+fee 4 71))))) in h. unfold duration,points. lia.
Qed.
Print Assumptions general.
Print Assumptions blank12.
Print Assumptions margin.
