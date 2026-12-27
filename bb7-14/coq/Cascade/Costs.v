From Cascade Require Export Blank.
Local Opaque batch turn fee Fww.
Lemma small n : batch_price n<=price n.
Proof. unfold batch_price,price. lia. Qed.
Lemma cascade_price : bill 768 batch batch_price.
Proof.
 intro n. pose proof (Weave.Costs.batch_bill n). pose proof (small n). lia.
Qed.
Lemma loaded_price : batch_price 7 + 768*2^7 <=768*2^seed.
Proof. exact (cascade_price 7). Qed.
Lemma big_seed : 43<=seed.
Proof. exact (fast_batch 7). Qed.
Lemma lot : 2*seed+7=quantity.
Proof. reflexivity. Qed.
Lemma total_price : spent batch batch_price quantity 7+768*2^7<=768*2^final.
Proof. exact (block_bill _ _ _ cascade_price quantity 7). Qed.
Local Opaque batch_price quantity.
Lemma seed_le : seed<=final.
Proof. exact (iter_rank _ _ 1 quantity 7 fast_batch2 ltac:(pose proof lot;lia)). Qed.
Local Opaque seed final.
Lemma full_bill : duration<=2^(final+11).
Proof.
 pose proof seed_le. pose proof loaded_price. pose proof total_price.
 pose proof (Nat.pow_le_mono_r 2 seed final ltac:(lia) seed_le).
 pose proof seven_price. pose proof (pow_small final). unfold duration.
 rewrite Nat.pow_add_r. change (2^11) with 2048. lia.
Qed.
Lemma small_time : duration<=Fww final.
Proof.
 pose proof seed_le. pose proof big_seed.
 exact (Nat.le_trans _ _ _ (time_to_rank final duration ltac:(lia) full_bill) (Fww_big final)).
Qed.
Print Assumptions cascade_price.
Print Assumptions full_bill.
Print Assumptions small_time.
