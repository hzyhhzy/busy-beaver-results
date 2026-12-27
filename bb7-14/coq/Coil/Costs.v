From Coil Require Export Growth.
From Higher Require Import Upper.

Lemma odd3 i : fits 128 i (down add2 add3 i) (tails 1 add2 ot one_fee i).
Proof.
 apply all_down;[lia|exact odd_base_fast|exact ot_bill|].
 intro n. unfold one_fee,add3,budget.
 rewrite Nat.pow_add_r. change (2^0) with 1. change (2^3) with 8.
 pose proof (pow_small n). lia.
Qed.
Lemma diag_bill : bill (budget 0) diag3 base_fee.
Proof.
 intro n. pose proof (odd3 (S n) 0) as h.
 unfold base_fee,diag3,budget in *.
 rewrite Nat.pow_succ_r' in h. change (2^0) with 1 in *.
 pose proof (pow_small n). lia.
Qed.
Lemma even_down i : fits 384 i (down diag3 idle i)
                                     (tails 0 diag3 base_fee (fun _=>0) i).
Proof.
 apply all_down;[lia|exact fast3|exact diag_bill|].
 intro n. unfold idle,budget. change (2^0) with 1. lia.
Qed.
Lemma inside i : scan i+3*budget i <=384*2^(descend i).
Proof.
 pose proof (even_down i 0) as h. change (2^0) with 1 in h.
 unfold scan,descend. lia.
Qed.
Lemma cycle_bill : bill 384 phase fee.
Proof.
 intro n. pose proof (inside (n+4)) as h.
 unfold fee,phase,budget in *.
 rewrite Nat.pow_add_r in h. change (2^4) with 16 in h.
 pose proof (pow_small n). lia.
Qed.
Print Assumptions diag_bill.
Print Assumptions inside.
Print Assumptions cycle_bill.

Lemma seed_price : scan 2<=384*2^seed.
Proof. exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (inside 2)). Qed.
Local Opaque seed phase count1 count2 count3.
Lemma room1 : 4*count1+80<=first.
Proof. exact (counts count1). Qed.
Lemma room2 : 4*count2+80<=second.
Proof. exact (counts count2). Qed.
Lemma ordered : seed<=first /\ first<=second /\ second<=final.
Proof.
 pose proof room1. pose proof room2. pose proof size1. pose proof size2. pose proof size3.
 split;[exact (lift 0 _ (Nat.le_0_l _))|].
 split;[exact (lift count1 count2 ltac:(lia))|exact (lift count2 count3 ltac:(lia))].
Qed.
Lemma batch_price k : spent phase fee k seed+384*2^seed<=384*2^(Nat.iter k phase seed).
Proof. exact (block_bill _ _ _ cycle_bill k seed). Qed.
Lemma full_bill : duration<=2^(final+11).
Proof.
 destruct ordered as [a [b c]].
 pose proof seed_price.
 pose proof (batch_price count1) as t1. fold first in t1.
 pose proof (batch_price count2) as t2. fold second in t2.
 pose proof (batch_price count3) as t3. fold final in t3.
 pose proof (Nat.pow_le_mono_r 2 seed final ltac:(lia) ltac:(lia)).
 pose proof (Nat.pow_le_mono_r 2 first final ltac:(lia) ltac:(lia)).
 pose proof (Nat.pow_le_mono_r 2 second final ltac:(lia) ltac:(lia)).
 pose proof (pow_small final). unfold duration.
 rewrite Nat.pow_add_r. change (2^11) with 2048. lia.
Qed.
Print Assumptions full_bill.
