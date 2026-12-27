From Shuttle Require Export Results.
From Jump Require Export Blank.
Local Opaque Fw Fww seed13 seed14 turns13 turn inner_time
             value13 Shuttle.Tables.count2 Shuttle.Tables.final.
Lemma exact_gap :
 duration + 12 = Shuttle.Tables.duration
            +8*Shuttle.Tables.points +2*points +inner_time (final+3).
Proof.
 unfold duration,Shuttle.Tables.duration,Shuttle.Tables.points,points,
        final,count2,price,Shuttle.Tables.price.
 lia.
Qed.
Local Opaque duration Shuttle.Tables.duration.
Lemma longer : Shuttle.Tables.duration+2*points+60 <= duration.
Proof.
 pose proof exact_gap. unfold Shuttle.Tables.points in H. lia.
Qed.
Lemma new_score : Shuttle.Tables.points+2<=points.
Proof.
 pose proof (Loom.Growth.grow Shuttle.Tables.final) as h.
 unfold points,final,Shuttle.Tables.points. lia.
Qed.
Local Opaque Shuttle.Tables.points points.
Lemma margin : points + 60 <=duration.
Proof. pose proof longer. lia. Qed.
Local Transparent Shuttle.Tables.points points.
Lemma increase x : 2*x+5<=Shuttle.Tables.points -> 4*twice x+7<=points.
Proof.
 unfold Shuttle.Tables.points,points,final. intro h.
 pose proof (turn_large Shuttle.Tables.final x ltac:(lia)).
 pose proof (below_twice x x (Nat.le_refl x)). lia.
Qed.
Local Opaque Shuttle.Tables.points points wiki_once omega.
Lemma lower :
 4*twice (2*wiki_once (wiki_once (omega 6))+2)+7<=points.
Proof. apply increase. pose proof Shuttle.Scale.double. lia. Qed.
Lemma lower_numeric :
 4*twice (2*wiki_once (wiki_once (2^22))+2)+7<=points.
Proof. apply increase. pose proof Shuttle.Scale.numeric. lia. Qed.
Definition earlier : Prop := ltac:(let T := type of Shuttle.Results.shuttle in exact T).
Theorem jump :
 earlier /\
 achieves standard duration points /\
 Shuttle.Tables.points+2<=points /\ points+60<=duration /\
 duration+12=Shuttle.Tables.duration+8*Shuttle.Tables.points+
                 2*points+inner_time (final+3) /\
 Shuttle.Tables.duration+2*points+60<=duration /\
 4*twice (2*wiki_once (wiki_once (omega 6))+2)+7<=points /\
 4*twice (2*wiki_once (wiki_once (2^22))+2)+7<=points /\
 (forall x,2*x+5<=Shuttle.Tables.points ->4*twice x+7<=points).
Proof.
 split;[exact Shuttle.Results.shuttle|].
 split;[exact Jump.Blank.blank14|].
 split;[exact new_score|]. split;[exact margin|]. split;[exact exact_gap|].
 split;[exact longer|]. split;[exact lower|]. split;[exact lower_numeric|exact increase].
Qed.
Check Shuttle.Results.shuttle.
Check jump.
Print Assumptions exact_gap.
Print Assumptions longer.
Print Assumptions increase.
Print Assumptions lower.
Print Assumptions jump.
