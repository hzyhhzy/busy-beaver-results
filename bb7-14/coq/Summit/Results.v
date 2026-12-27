From Summit Require Export Gap.

Definition previous : Prop := ltac:(let T:=type of Old.original in exact T).
Theorem summit :
 previous /\ achieves Net.standard Net.total Net.result /\
 Trawl.total<Net.result /\ Net.result<=Net.total /\
 6*rank twice 8 (rank twice 7 8)+25<=Net.result /\
 6*rank twice 8 (rank twice 5 Trawl.total)+25<=Net.result /\
 6*rise Fww 8 (rise Fww 7 8)+25<=Net.result /\
 6*rise Fww 8 (rise Fww 5 Trawl.total)+25<=Net.result /\
 (forall n d, runs Net.standard n (Tape.blank A) d -> state d=Z -> n=Net.total).
Proof.
 split;[exact Old.original|].
 destruct Net.halt as [a [b c]].
 split;[exists Net.finish14; exact (conj Net.normal (conj a b))|].
 split;[exact Gap.longer|]. split;[exact c|].
 split;[exact Height.wiki_lower|]. split;[exact Gap.second_gap|].
 split;[exact Height.lower|]. split;[exact (Height.strong _ Gap.room)|exact Net.unique].
Qed.
Check Old.original.
Check summit.
Print Assumptions summit.
