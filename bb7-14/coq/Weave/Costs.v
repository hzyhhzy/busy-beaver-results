From Weave Require Export Growth.

Lemma preloaded k :
 rcost k + 2*budget k*2^(tower diag3 k 0) <= 384*2^(ret k).
Proof.
 pose proof (even_down k (tower diag3 k 0)) as r.
 pose proof (all_prices 0 diag3 base_fee ltac:(lia) fast3 diag_bill k 0) as h.
 unfold rcost,ret. nia.
Qed.
Lemma cycle_bill : bill 384 turn fee.
Proof.
 intro n. pose proof (preloaded (n+2)) as h.
 pose proof (Nat.le_mul_r (2*budget (n+2)) (2^(tower diag3 (n+2) 0))
              ltac:(pose proof (pow_small (tower diag3 (n+2) 0));lia)).
 unfold fee,turn,budget in *.
 rewrite Nat.pow_add_r in H,h. change (2^2) with 4 in H,h.
 pose proof (pow_small n). lia.
Qed.
Local Opaque fee turn.
Lemma seven_price : base_fee 0<=128*2^7.
Proof.
 pose proof (diag_bill 0) as r.
 change (base_fee 0+128*1<=128*2^7) in r. lia.
Qed.
Lemma lots n : 128*2^n<=2^(batch n).
Proof.
 change (2^7*2^n<=2^(batch n)). rewrite <-Nat.pow_add_r.
 apply Nat.pow_le_mono_r;[lia|pose proof (fast_batch n);lia].
Qed.
Lemma settled n :
 spent turn fee (n+2) 7+384*2^7<=384*2^(batch n).
Proof. exact (block_bill _ _ _ cycle_bill (n+2) 7). Qed.
Lemma batch_bill : bill 768 batch price.
Proof.
 intro n. pose proof (lots n). pose proof seven_price. pose proof (settled n).
 pose proof (pow_small n). unfold price. lia.
Qed.

Local Opaque batch price.
Lemma full_bill : duration<=2^(final+11).
Proof.
 pose proof (block_bill _ _ _ batch_bill 8 7) as h. fold before in h.
 pose proof (cycle_bill before) as h1. fold final in h1.
 pose proof seven_price.
 pose proof (four before) as e. fold final in e.
 pose proof (Nat.pow_le_mono_r 2 before final ltac:(lia) ltac:(lia)).
 pose proof (pow_small final). unfold duration.
 rewrite Nat.pow_add_r. change (2^11) with 2048. lia.
Qed.
Print Assumptions cycle_bill.
Print Assumptions batch_bill.
Print Assumptions full_bill.
