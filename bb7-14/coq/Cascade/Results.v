From Cascade Require Export Bound.

Definition previous : Prop := ltac:(let T:=type of Weave.Results.weave in exact T).
Theorem cascade :
 previous /\ achieves standard duration points /\
 Weave.Tables.duration<points /\ points+27<=duration /\
 8*rank twice 2 (rank twice 1 7)+9<=points /\
 8*Nat.iter (4*wiki_once 7) wiki_once Weave.Tables.duration+9<=points /\
 (forall k,k+9<=quantity ->8*Nat.iter k wiki_once Weave.Tables.duration+9<=points) /\
 duration<=2^(final+11) /\ duration<=rise Fww 3 7.
Proof.
 split;[exact Weave.Results.weave|]. split;[exact Cascade.Blank.blank14|].
 split;[exact longer|]. split;[exact margin|].
 split;[exact plain|]. split;[exact gap|]. split;[exact lifted|].
 split;[exact full_bill|exact bound].
Qed.
Check Weave.Results.weave.
Check cascade.
Print Assumptions cascade.
