From Coil Require Export Gap.

Local Opaque seed phase Fw Fww turn count1 count2 count3
             duration Spool.Tables.duration twice omega wiki_once.
Lemma initial : 4*omega 6<=seed.
Proof. pose proof (below_omega 6). pose proof base_large. lia. Qed.
Lemma batch1 x : 4*x<=seed -> 4*wiki_once x<=first.
Proof.
 intro h. pose proof seed_large. pose proof size1.
 exact (reach 0 count1 x ltac:(change (x<=seed);lia) ltac:(lia)).
Qed.
Lemma batch2 x : 4*x<=first -> 4*wiki_once x<=second.
Proof.
 intro h. pose proof room1. pose proof size2.
 exact (reach count1 count2 x ltac:(change (x<=first);lia) ltac:(lia)).
Qed.
Lemma batch3 x : 4*x<=second -> 4*wiki_once x<=final.
Proof.
 intro h. pose proof room2. pose proof size3.
 exact (reach count2 count3 x ltac:(change (x<=second);lia) ltac:(lia)).
Qed.
Lemma lifted x : 4*x<=seed ->
   8*wiki_once (wiki_once (wiki_once x))+14<=points /\
   4*Nat.iter (wiki_once (wiki_once x)) twice Spool.Tables.duration+14<=points.
Proof.
 intro h. pose proof (batch2 _ (batch1 _ h)).
 split;[pose proof (batch3 _ H);unfold points;lia|exact (gap _ H)].
Qed.
Definition previous : Prop := ltac:(let T:=type of Spool.Results.spool in exact T).
Theorem coil :
 previous /\ achieves standard duration points /\
 Spool.Tables.duration<points /\ points+76<=duration /\
 8*wiki_once (wiki_once (wiki_once (omega 6)))+14<=points /\
 4*Nat.iter (wiki_once (wiki_once (omega 6))) twice Spool.Tables.duration+14<=points /\
 (forall x,4*x<=seed ->
   8*wiki_once (wiki_once (wiki_once x))+14<=points /\
   4*Nat.iter (wiki_once (wiki_once x)) twice Spool.Tables.duration+14<=points) /\
 duration<=2^(final+11).
Proof.
 split;[exact Spool.Results.spool|].
 split;[exact Coil.Blank.blank14|].
 split;[exact longer|]. split;[exact margin|].
 destruct (lifted _ initial) as [a b].
 split;[exact a|]. split;[exact b|]. split;[exact lifted|exact full_bill].
Qed.
Check Spool.Results.spool.
Check coil.
Print Assumptions initial.
Print Assumptions lifted.
Print Assumptions coil.
