From Thread Require Export Bound.

Definition previous : Prop := ltac:(let T:=type of Helix.Results.helix in exact T).
Theorem thread :
 previous /\ achieves standard duration points /\
 W13.Rounds.duration<points /\ points+134<=duration /\ duration<W14.Rounds.credit /\
 4*Wiki.Scale.twice Helix.Boot.duration+9<=points /\
 4*Wiki.Scale.plus (level 5-2) (64+4*W13.Rounds.duration)+9<=points /\
 4*Nat.iter 6 Wiki.Scale.twice (2*Jwiki+1)+9<=points /\
 (forall n d, runs standard n (blank A) d -> state d=Z -> n=duration).
Proof.
 split;[exact Helix.Results.helix|]. split;[exact blank12|].
 destruct between as [a b]. split;[exact a|]. split;[exact margin|]. split;[exact b|].
 split;[exact from_helix|]. split;[exact from_13|]. split;[exact large|].
 destruct blank12 as [y [r [hy _]]]. intros n d h j. exact (exact_halt r hy h j).
Qed.
Check Helix.Results.helix.
Check thread.
Print Assumptions thread.
