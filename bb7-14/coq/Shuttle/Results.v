From Shuttle Require Export Scale.
Local Opaque points duration time14 value13 wiki_once omega.
Definition earlier : Prop := ltac:(let T := type of Loom.Results.loom in exact T).
Theorem shuttle :
 earlier /\
 achieves standard duration points /\
 time14 < points /\ points+26<=duration /\
 4*wiki_once (wiki_once (2^22))+9<=points /\
 4*wiki_once (wiki_once (omega 6))+9<=points /\
 4*Nat.iter (wiki_once (omega 6)) twice time14+9<=points /\
 (forall x,4*x+8<=score13 ->
     4*wiki_once x+9<=points /\ 4*Nat.iter x twice time14+9<=points).
Proof.
 split;[exact Loom.Results.loom|].
 split;[exact blank14|]. split;[exact time_gap|]. split;[exact margin|].
 split;[exact numeric|]. split;[exact double|]. split;[exact cross|].
 intros x h. unfold score13 in h. split; [apply twice_once|apply gap];lia.
Qed.
Check Loom.Results.loom.
Check shuttle.
Print Assumptions shuttle.
