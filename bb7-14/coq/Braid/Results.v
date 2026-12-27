From Braid Require Export Compare.

Definition previous1 : Prop := ltac:(let T:=type of Weave.Results.weave in exact T).
Definition previous2 : Prop := ltac:(let T:=type of Helix.Results.helix in exact T).
Theorem braid :
 previous1 /\ previous2 /\ achieves standard duration points /\
 Spool.Tables.duration<points /\ points+31<=duration /\
 4*Nat.iter 3 wiki_once (omega 6)+12<=points /\
 (forall k, k<=Nat.iter 2 wiki_once 7 ->
    4*Nat.iter k Wiki.Scale.twice Spool.Tables.duration+12<=points) /\
 (forall n d, runs standard n (blank A) d -> state d=Z -> n=duration).
Proof.
 split;[exact Weave.Results.weave|]. split;[exact Helix.Results.helix|].
 split;[exact blank13|]. split;[exact longer|]. split;[exact margin|].
 split;[exact plain|]. split;[exact many|].
 destruct blank13 as [y [r [hy _]]]. intros n d h j. exact (exact_halt r hy h j).
Qed.
Check Weave.Results.weave.
Check Helix.Results.helix.
Check braid.
Print Assumptions braid.
