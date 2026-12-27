From Helix Require Export Bound.

Definition previous : Prop := ltac:(let T:=type of Wide.Results.wide in exact T).
Theorem helix :
 previous /\ achieves standard duration points /\
 Jet.Pair.duration<points /\ points+144<=duration /\ duration<W13.Rounds.credit /\
 4*Nat.iter 2 Wiki.Scale.twice Jet.Pair.duration+11<=points /\
 4*Nat.iter 4 Wiki.Scale.twice (2*Jwiki+1)+11<=points /\
 (forall n d, runs standard n (blank A) d -> state d=Z -> n=duration).
Proof.
 split;[exact Wide.Results.wide|]. split;[exact blank12|].
 destruct between as [a b]. split;[exact a|]. split;[exact margin|]. split;[exact b|].
 split;[exact from_jet|]. split;[exact large|].
 destruct blank12 as [y [r [hy _]]]. intros n d h j. exact (exact_halt r hy h j).
Qed.
Check Wide.Results.wide.
Check helix.
Print Assumptions helix.
