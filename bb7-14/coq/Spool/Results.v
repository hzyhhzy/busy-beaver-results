From Spool Require Export Gap.

Local Opaque seed seed13 turn inner_time Jump.Tables.duration
             count1 count2 Fw Fww.
Lemma headroom x : 2*x<=before -> S x+2<=count1.
Proof.
 intro h. pose proof room0. pose proof size1.
 pose proof start_order. pose proof first_bound. pose proof enough. lia.
Qed.
Lemma gain k j x : S x+k<=j -> x<=Nat.iter k turn seed ->
 2*wiki_once x<=Nat.iter j turn seed.
Proof.
 intros e h.
 eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact (next_wiki x x (Nat.le_refl x))|].
 eapply Nat.le_trans;[exact (full x (S x) _ _ h (Nat.le_refl _))|].
 rewrite <-iter_cat. exact (iter_rank _ _ _ _ _ Loom.Growth.grow e).
Qed.
Lemma batch_one x : 2*x<=before ->2*wiki_once x<=middle.
Proof.
 intro h. exact (gain 2 _ _ (headroom _ h) (ltac:(change (x<=before);lia))).
Qed.
Lemma batch_two x : 2*x<=middle ->4*wiki_once x+9<=points.
Proof.
 intro h. pose proof (gain count1 _ _ (room4 _ h) (ltac:(change (x<=middle);lia))).
 unfold points,final. lia.
Qed.

Local Transparent seed.
Lemma seed_price : inner_time 2<=384*2^seed.
Proof. exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (Jump.Bill.inside 2)). Qed.
Local Opaque seed.
Lemma batch_price k : spent turn price k seed+384*2^seed<=384*2^(Nat.iter k turn seed).
Proof. exact (block_bill _ _ _ Jump.Bill.cycle_bill k seed). Qed.
Lemma full_bill : duration<=2^(final+11).
Proof.
 destruct ordered as [a [b c]].
 pose proof seed_price.
 pose proof (batch_price 2) as t1. fold before in t1.
 pose proof (batch_price count1) as t2. fold middle in t2.
 pose proof (batch_price count2) as t3. fold final in t3.
 pose proof (Nat.pow_le_mono_r 2 before middle ltac:(lia) b).
 pose proof (Nat.pow_le_mono_r 2 middle final ltac:(lia) c).
 pose proof (pow_small final). unfold duration.
 rewrite Nat.pow_add_r. change (2^11) with 2048. lia.
Qed.
Local Opaque final duration before middle omega wiki_once twice.
Lemma two_more : 2*twice (twice (omega 6))<=before.
Proof.
 eapply Nat.le_trans;[|exact enter].
 apply Nat.mul_le_mono_l. apply below_twice. apply below_twice.
 pose proof (below_omega 6). pose proof first_bound. lia.
Qed.
Lemma large :
 4*wiki_once (wiki_once (twice (twice (omega 6))))+9<=points.
Proof. exact (batch_two _ (batch_one _ two_more)). Qed.
Lemma precise :
 4*Nat.iter (wiki_once (twice (twice (omega 6)))) twice Jump.Tables.duration+9<=points.
Proof. exact (gap _ (batch_one _ two_more)). Qed.
Lemma lifted x : 2*x<=before ->
 4*wiki_once (wiki_once x)+9<=points /\
 4*Nat.iter (wiki_once x) twice Jump.Tables.duration+9<=points.
Proof. intros h. split;[apply batch_two|apply gap];apply batch_one;assumption. Qed.
Definition previous : Prop := ltac:(let T := type of Jump.Strong.stronger in exact T).
Theorem spool :
 previous /\ achieves standard duration points /\
 Jump.Tables.duration<points /\ points+69<=duration /\
 4*wiki_once (wiki_once (twice (twice (omega 6))))+9<=points /\
 4*Nat.iter (wiki_once (twice (twice (omega 6)))) twice Jump.Tables.duration+9<=points /\
 (forall x,2*x<=before ->
   4*wiki_once (wiki_once x)+9<=points /\
   4*Nat.iter (wiki_once x) twice Jump.Tables.duration+9<=points) /\
 duration<=2^(final+11).
Proof.
 split;[exact Jump.Strong.stronger|].
 split;[exact Spool.Blank.blank14|].
 split;[exact longer|]. split;[exact margin|]. split;[exact large|].
 split;[exact precise|]. split;[exact lifted|exact full_bill].
Qed.
Check Jump.Strong.stronger.
Check spool.
Print Assumptions full_bill.
Print Assumptions large.
Print Assumptions precise.
Print Assumptions spool.
