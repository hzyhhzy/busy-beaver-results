From Higher Require Import Core.
From Twelve Require Export Locate.
From Flare Require Export Switch.

Definition v_zero n := 4*n+10+wait_odd n.
Definition one_tail n := 4*n+11.
Definition no_tail n := 4*n+9.
Definition idle (n:nat) := n.
Definition descend k := down diag idle k 0.
Definition first_fee k := tails diag v_zero one_tail k 0.
Definition last_fee k := tails diag v_zero no_tail k 0.
Definition middle := descend 3.
Definition outnum := descend (S middle).
Definition credit := 2*outnum+5.
Definition duration := 61 + (first_fee 3 + last_fee (S middle)).
Lemma no_guard : closed free diag.
Proof. exact (fun _ _ => Logic.I). Qed.
Lemma call_zero : vpath free 0 diag v_zero.
Proof.
  intros n z _. exact (cat (gate_v n z) (odd_call n z)).
Qed.
Lemma restart k z : runs body (first_fee k) (X (2*k) 0 (R (U z)))
                             (repeat_at (descend k) z).
Proof.
  rewrite <-(Nat.add_0_r (2*k)).
  exact (run_r free diag v_zero 0 Logic.I no_guard call_zero
       idle one_tail (U z) (fun x=>repeat_at x z) (fun n _=>gate_r n z) k 0 Logic.I).
Qed.
Lemma finish_call k : runs body (last_fee k) (X (2*k) 0 (R nil)) (stop (descend k)).
Proof.
  rewrite <-(Nat.add_0_r (2*k)).
  exact (run_r free diag v_zero 0 Logic.I no_guard call_zero
       idle no_tail nil stop (fun n _=>gate_stop n) k 0 Logic.I).
Qed.
Local Opaque diag descend first_fee last_fee.
Lemma sum_run : runs body (first_fee 3 + last_fee (S middle))
                           (X 6 0 (R (U nil))) (stop outnum).
Proof.
  pose proof (restart 3 nil) as h. unfold repeat_at in h.
  change (runs body (first_fee 3) (X 6 0 (R (U nil))) (X (2*S middle) 0 (R nil))) in h.
  exact (cat h (finish_call (S middle))).
Qed.
Lemma score_stop n : score (stop n)=2*n+5.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque middle outnum.
Theorem blank_run : achieves flare duration credit.
Proof.
  pose proof (trans_run iso (cat init sum_run)) as run.
  exists (translate rename false (stop outnum)).
  split; [exact run|]. split; [reflexivity|]. rewrite trans_score. exact (score_stop outnum).
Qed.
Local Opaque middle first_fee last_fee outnum.
Lemma extra : credit+53<=duration.
Proof.
  pose proof (time_score sum_run) as H.
  rewrite score_stop in H.
  change (2*outnum+5<=8+(first_fee 3 + last_fee (S middle))) in H.
  unfold credit, duration. lia.
Qed.
Print Assumptions restart.
Print Assumptions finish_call.
Print Assumptions blank_run.
Print Assumptions extra.
