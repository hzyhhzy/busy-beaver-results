From Weave Require Export Bound.

Definition previous : Prop := ltac:(let T:=type of Coil.Results.coil in exact T).
Theorem weave :
 previous /\ achieves standard duration points /\
 Coil.Tables.duration<points /\ points+99<=duration /\
 32*Nat.iter 8 wiki_once 7+12<=points /\
 4*twice (4*Nat.iter 8 wiki_once 7)+8<=points /\
 32*Nat.iter 4 wiki_once Coil.Tables.duration+12<=points /\
 4*twice (4*Nat.iter 4 wiki_once Coil.Tables.duration)+8<=points /\
 duration<=2^(final+11) /\
 duration<=rise Fww 2 (Fww 7).
Proof.
 split;[exact Coil.Results.coil|]. split;[exact Weave.Blank.blank14|].
 split;[exact longer|]. split;[exact margin|].
 destruct plain as [a b]. destruct gap as [u v].
 split;[exact a|]. split;[exact b|]. split;[exact u|]. split;[exact v|].
 split;[exact full_bill|exact bound].
Qed.
Check Coil.Results.coil.
Check weave.
Print Assumptions weave.
