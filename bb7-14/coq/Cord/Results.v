From Cord Require Export Top.
From Cord Require Import Boot Blank Growth Gap.

Definition previous : Prop := ltac:(let T:=type of Braid.Results.braid in exact T).
Theorem cord :
 previous /\ achieves standard duration points /\
 Braid.Paths.duration<Coil.Tables.points /\ Coil.Tables.duration<points /\
 points+29<=duration /\ 4*duration+8<=Weave.Tables.points /\
 4*Nat.iter 4 wiki_once (omega 6)+10<=points /\
 (forall k, k<=Nat.iter 3 wiki_once 7 ->
    4*Nat.iter k Wiki.Scale.twice Coil.Tables.duration+10<=points) /\
 (forall n d, runs standard n (blank A) d -> state d=Z -> n=duration).
Proof.
 split;[exact Braid.Results.braid|]. split;[exact blank13|].
 split;[exact Cord.Order.order|]. split;[exact longer|]. split;[exact margin|]. split;[exact faster|].
 split;[exact plain|]. split;[exact many|].
 destruct blank13 as [y [r [hy _]]]. intros n d h j. exact (exact_halt r hy h j).
Qed.
Check Braid.Results.braid.
Check Coil.Results.coil.
Check cord.
Print Assumptions cord.
