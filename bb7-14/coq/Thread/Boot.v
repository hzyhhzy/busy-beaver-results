From Higher Require Import Core.
From Wide Require Export Results Gap.
From Flare Require Export Results.
From Helix Require Export Results.
From Thread Require Export Switch.

Definition v_zero n := 4*n+8+wait_odd n.
Definition idle (n:nat):=n.
Definition fee i d:=tails diag v_zero (fun n=>4*n+d) (index i) 0.
Definition at_level i w:=X (2*index i) 0 (R w).
Definition duration:=142+(fee 0 11+(fee 1 11+(fee 2 11+(fee 3 11+(fee 4 11+(fee 5 11+fee 6 9)))))).
Definition points:=2*level 6+5.
Lemma keep_diag : closed even diag.
Proof. exact (fun n _=>diag_even n). Qed.
Lemma call_zero : vpath 0 diag v_zero.
Proof.
 intros n z e. exact (cat (gate_v n z e) (odd_call n z)).
Qed.
Lemma equiv i : down diag idle (index i) 0=level i.
Proof. rewrite at_index. reflexivity. Qed.
Lemma general i d w goal : (forall n,even n->runs body (4*n+d) (X 0 n (R w)) (goal n)) ->
 runs body (fee i d) (at_level i w) (goal (level i)).
Proof.
 intro h. unfold at_level. rewrite <-(Nat.add_0_r (2*index i)),<-equiv.
 exact (run_r diag v_zero 0 e_zero keep_diag call_zero
      idle (fun n=>4*n+d) w goal h (index i) 0 e_zero).
Qed.
Lemma next_mark i w : mark (level i) w=at_level (S i) w.
Proof. unfold mark,at_level. rewrite at_next. reflexivity. Qed.
Local Opaque diag index level fee.
Definition tail k:=zeros k (U nil).
Lemma call i k : runs body (fee i 11) (at_level i (tail (S k))) (at_level (S i) (tail k)).
Proof.
 rewrite <- (next_mark i _).
 exact (general i 11 _ (fun n=>mark n (tail k)) (fun n=>more n (tail k))).
Qed.
Lemma call6 : runs body (fee 6 9) (at_level 6 (tail 0)) (stop (level 6)).
Proof. exact (general 6 9 _ stop finish). Qed.
Definition all_calls:=cat (call 0 5) (cat (call 1 4) (cat (call 2 3)
             (cat (call 3 2) (cat (call 4 1) (cat (call 5 0) call6))))).
Lemma start : runs body 142 (blank B) (at_level 0 (tail 6)).
Proof. unfold at_level. rewrite idx_zero. exact init. Qed.
Lemma complete : runs body duration (blank B) (stop (level 6)).
Proof. exact (cat start all_calls). Qed.
Local Opaque duration.
Theorem blank12 : achieves standard duration points.
Proof.
 exists (translate rename false (stop (level 6))).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+134<=duration.
Proof.
 pose proof (time_score all_calls) as h. rewrite score_of in h.
 change (2*level 6+5<=8+(fee 0 11+(fee 1 11+(fee 2 11+(fee 3 11+(fee 4 11+(fee 5 11+fee 6 9))))))) in h. unfold duration,points. lia.
Qed.
Print Assumptions general.
Print Assumptions blank12.
Print Assumptions margin.
