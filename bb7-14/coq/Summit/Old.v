From Cascade Require Export Results.
From Higher Require Export TrawlScale.

Local Opaque Cascade.Tables.duration result Fww first.
Lemma four_up : Cascade.Tables.duration<=rise Fww 5 7.
Proof.
 exact (Nat.le_trans _ _ _ Cascade.Bound.bound (rise_rank Fww 3 5 7 Fww_fast ltac:(lia))).
Qed.
Lemma prior_room : Nat.iter 7 (rise Fww 5) Cascade.Tables.duration<=rise Fww 6 7.
Proof.
 change (Nat.iter 7 (rise Fww 5) Cascade.Tables.duration<=Nat.iter (7+1) (rise Fww 5) 7).
 rewrite iter_cat. exact (iter_mono _ (rise_mono _ Fww_fast Fww_mono 5) 7 _ _ four_up).
Qed.
Local Opaque rank rise twice.
Lemma trawl_gap :
 6*rank twice 7 (Nat.iter 7 (rank twice 5) Cascade.Tables.duration)+22<=result.
Proof.
 eapply Nat.le_trans;[|exact TrawlScale.lower].
 apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l. apply TrawlScale.below.
 eapply Nat.le_trans;[|exact prior_room].
 exact (below_it _ _ (fun x=>TrawlScale.below 5 x x (Nat.le_refl _))
                     (rise_mono _ Fww_fast Fww_mono 5) 7 _ _ (Nat.le_refl _)).
Qed.
Lemma trawl_longer : Cascade.Tables.duration<Trawl.result.
Proof.
 pose proof TrawlScale.lower.
 pose proof Cascade.Bound.bound.
 pose proof (rise_rank Fww 3 6 7 Fww_fast ltac:(lia)).
 pose proof (rise_fast Fww 7 Fww_fast (rise Fww 6 7)). lia.
Qed.
Lemma blank : achieves Trawl.standard Trawl.total Trawl.result.
Proof.
 exists Trawl.finish14. destruct Trawl.halt as [a [b c]].
 exact (conj Trawl.normal (conj a b)).
Qed.
Definition previous : Prop := ltac:(let T:=type of Cascade.Results.cascade in exact T).
Theorem original :
 previous /\ achieves Trawl.standard Trawl.total Trawl.result /\
 Cascade.Tables.duration<Trawl.result /\ Trawl.result<=Trawl.total /\
 6*rank twice 7 (rank twice 6 7)+22<=Trawl.result /\
 6*rank twice 7 (Nat.iter 7 (rank twice 5) Cascade.Tables.duration)+22<=Trawl.result.
Proof.
 split;[exact Cascade.Results.cascade|]. split;[exact blank|].
 split;[exact trawl_longer|]. split;[exact (proj2 (proj2 Trawl.halt))|].
 split;[exact TrawlScale.wiki_lower|exact trawl_gap].
Qed.
Print Assumptions trawl_gap.
Print Assumptions original.
