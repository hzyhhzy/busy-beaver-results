From Eleven Require Export Grow.

Definition V1 := FwN 1.
Definition V2 := FwN 2.
Definition bound m := V2 (V2 (Nat.iter m Fw 64)).
Definition payout := 2*outcome+4.
Lemma factor (f:nat->nat) : f 0=2 ->
   down f unit 4 0 = chain f 1 (chain f 2 (chain f 2 (chain f 2 2))).
Proof.
  intros H.
  change (chain f 1 (chain f 2 (chain f 3 (chain f 4 0))) = chain f 1 (chain f 2 (chain f 2 (chain f 2 2)))).
  rewrite low0,H. rewrite (low2 f 2). rewrite H. reflexivity.
Qed.
Lemma break_up : outcome=ev 1 (ev 2 (ev 2 (ev 2 2))).
Proof. exact (factor diag d0). Qed.
Lemma twice : dominates 2 (ev 2) V2.
Proof. exact (ev_dom 2). Qed.
Lemma once : dominates 2 (ev 1) V1.
Proof. exact (ev_dom 1). Qed.
Local Opaque ev diag Fw V1 V2 FwN outcome boost.
Lemma ignite : 2*Nat.iter boost Fw 64+2<=ev 2 2.
Proof. rewrite seed_ev. apply fuel; exact seed8. Qed.
Lemma climb x v : 2*x+2<=v ->
  2*V1 (V2 (V2 x))+2 <= ev 1 (ev 2 (ev 2 v)).
Proof.
  intros H. apply once. apply twice. apply twice. exact H.
Qed.
Lemma final_value : 2*V1 (bound boost)+2 <= outcome.
Proof. rewrite break_up. apply climb. exact ignite. Qed.
Theorem new_floor h : 4*V1 (bound boost)+8 <= score (terminal h).
Proof.
  rewrite mass. pose proof final_value. lia.
Qed.
Print Assumptions break_up.
Print Assumptions new_floor.
