From Cord Require Export Order.
From Cord Require Import Boot Blank Growth.

Lemma less n : one n<=Braid.Paths.price n.
Proof. unfold one,Braid.Paths.price,back. lia. Qed.
Lemma saves i : spent turn one i seed<=spent turn Braid.Paths.price i seed.
Proof.
 induction i;[apply Nat.le_refl|].
 change (spent turn one i seed+one (width i)<=spent turn Braid.Paths.price i seed+Braid.Paths.price (width i)).
 apply Nat.add_le_mono;[exact IHi|exact (less _)].
Qed.
Local Opaque width Braid.Paths.count0 turn seed one amount.
Lemma from_seed i b : seed<=b -> width i<=b -> cost0 i<=3*amount b.
Proof.
 intros h u. pose proof (mono_amt _ _ h). pose proof (mono_amt _ _ u).
 pose proof (per_loop i). pose proof (saves i).
 pose proof seed_cost. unfold cost0,back. change (0+2) with 2. lia.
Qed.
Lemma after_jump x i : good x -> Braid.Paths.count0 x<=i -> x<=width i.
Proof.
 intros h u. eapply Nat.le_trans;[exact (rounds_big x h)|].
 exact (lifted _ _ u).
Qed.
Lemma ordered4 : seed<=first /\ first<=second /\ second<=third /\ third<=final.
Proof.
 split;[exact (after_jump _ _ seed_good (Nat.le_refl _))|].
 split;[exact (after_jump _ _ first_ok (Nat.le_succ_diag_r _))|].
 split;[exact (after_jump _ (S(S(Braid.Paths.count0 second))) second_ok ltac:(lia))|].
 exact (after_jump _ _ third_ok (Nat.le_refl _)).
Qed.
Local Opaque first second third final cost0.
Lemma total : duration<=20*amount final.
Proof.
 destruct ordered4 as [a [b [c d]]].
 pose proof (from_seed (Braid.Paths.count0 seed) final ltac:(lia) ltac:(rewrite <-batch1;lia)).
 pose proof (from_seed (S(Braid.Paths.count0 first)) final ltac:(lia) ltac:(rewrite <-batch2;lia)).
 pose proof (from_seed (S(S(Braid.Paths.count0 second))) final ltac:(lia) ltac:(rewrite <-batch3;lia)).
 pose proof (from_seed (Braid.Paths.count0 third) final ltac:(lia) ltac:(rewrite <-batch4;lia)).
 pose proof (mono_amt seed final ltac:(lia)). pose proof seed_cost. pose proof (amt final).
 unfold duration,back. change (0+2) with 2. lia.
Qed.
Local Opaque duration Fww.
Lemma upper4 : duration<=Fww final.
Proof.
 destruct ordered4 as [a [b [c d]]]. pose proof room.
 exact (Nat.le_trans _ _ _ total (cover final ltac:(lia))).
Qed.

Local Opaque Weave.Tables.batch Weave.Tables.turn.
Lemma coupled i n : i<=n+1 -> width i+2<=Weave.Tables.batch n.
Proof.
 intro h. pose proof (Weave.Growth.lifts _ _ h). pose proof (Cord.Order.paired i). lia.
Qed.
Lemma include_seed : seed+2<=Nat.iter 1 Weave.Tables.batch 7.
Proof. rewrite <-level0. exact (coupled 0 7 ltac:(lia)). Qed.
Lemma include_first : first+2<=Nat.iter 2 Weave.Tables.batch 7.
Proof.
 rewrite batch1. exact (coupled (Braid.Paths.count0 seed) (Nat.iter 1 Weave.Tables.batch 7)
             ltac:(pose proof include_seed;pose proof (Braid.Parity.size _ seed_good);lia)).
Qed.
Lemma include_second : second+2<=Nat.iter 3 Weave.Tables.batch 7.
Proof.
 rewrite batch2. exact (coupled (S(Braid.Paths.count0 first)) (Nat.iter 2 Weave.Tables.batch 7)
             ltac:(pose proof include_first;pose proof (Braid.Parity.size _ first_ok);lia)).
Qed.
Lemma include_third : third+2<=Nat.iter 4 Weave.Tables.batch 7.
Proof.
 rewrite batch3. exact (coupled (S(S(Braid.Paths.count0 second))) (Nat.iter 3 Weave.Tables.batch 7)
             ltac:(pose proof include_second;pose proof (Braid.Parity.size _ second_ok);lia)).
Qed.
Lemma include_final : final+2<=Nat.iter 5 Weave.Tables.batch 7.
Proof.
 rewrite batch4. exact (coupled (Braid.Paths.count0 third) (Nat.iter 4 Weave.Tables.batch 7)
             ltac:(pose proof include_third;pose proof (Braid.Parity.size _ third_ok);lia)).
Qed.
Lemma room4 : final+2<=Weave.Tables.before.
Proof.
 eapply Nat.le_trans;[exact include_final|].
 exact (iter_rank _ 2 5 8 7 Weave.Growth.fast_batch2 ltac:(lia)).
Qed.
Local Opaque Weave.Tables.before.
Theorem faster : 4*duration+8<=Weave.Tables.points.
Proof.
 pose proof (Weave.Growth.large Weave.Tables.before final ltac:(pose proof room4;lia)).
 pose proof upper4. unfold Weave.Tables.points,Weave.Tables.final. lia.
Qed.
Print Assumptions total.
Print Assumptions upper4.
Print Assumptions faster.
