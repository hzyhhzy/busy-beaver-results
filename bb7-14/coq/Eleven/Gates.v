From Higher Require Import Core.
From Eleven Require Export Traces.

Definition c_zero n := match n with
    0 => 8 | S _ => 4*n+8+wait_odd n end.
Definition r_zero n := 4*n+8.
Definition zero_ok:valid 0 := or_introl eq_refl.
Definition ev k n := chain diag k n.
Definition unit (x:nat) := x.
Definition finish_value k n := down diag unit k n.
Definition finish_time k n := tails diag c_zero r_zero k n.

Section Even.
Variable h:bool.
Local Notation t := (raw h).
Lemma v_zero : vpath h valid 0 diag c_zero.
Proof.
  intros n z Hn. destruct n as [|n].
  - exact (zero_v h z).
  - destruct Hn as [H|H]; [discriminate|].
    exact (cat (gate_v h (S n) z (ok3 _ H)) (odd_call h (S n) z)).
Qed.
Lemma even_call k : vpath h valid (2*k+0) (chain diag k) (costs diag c_zero k).
Proof. exact (run_v h valid diag c_zero 0 zero_ok stable v_zero k). Qed.
Lemma last_r k n : valid n -> (k=0 -> ok n) ->
    runs t (finish_time k n) (X (2*k) n (R nil)) (final (finish_value k n)).
Proof.
  revert n. induction k as [|k IH];intros n Hn Hlast.
  - exact (gate_r h n (ok3 _ (Hlast eq_refl))).
  - replace (2*S k) with (S(S(2*k+0))) by lia.
    via (more_r h (2*k+0) n nil).
    via (repeat_path h valid _ _ _ (kept _ _ zero_ok stable k) (even_call k)
         (S n) 0 (R nil) zero_ok).
    pose proof (positive (S k) n Hn) as H.
    specialize (IH (value diag k n) (or_intror H) (fun _ => H)).
    rewrite Nat.add_0_r. last IH. all:unfold finish_time;cbn [tails];unfold spent0;lia.
Qed.
End Even.

Definition total_time := 41+finish_time 4 0.
Definition outcome := finish_value 4 0.
Definition terminal h := translate (change_name h) false (final outcome).
Lemma at_z h : state (terminal h)=Z.
Proof. destruct h;reflexivity. Qed.
Lemma mass h : score (terminal h)=2*outcome+4.
Proof. unfold terminal. rewrite trans_score. apply weight_final. Qed.
Lemma run_ember h : runs (ember h) total_time (blank A) (terminal h).
Proof.
  assert (r:runs (raw h) total_time (blank B) (final outcome)).
  { via (init h). last (last_r h 4 0 zero_ok ltac:(discriminate)). }
  pose proof (trans_run (iso h) r) as z. destruct h; exact z.
Qed.
Print Assumptions run_ember.
Print Assumptions mass.
