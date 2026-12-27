From Horn Require Export Gap.
From Wiki Require Import Scale.

Local Opaque Net.total Fww seed result rise rank twice omega f.
Lemma explicit_limit x : x<=2*seed+2 ->
 6*rank twice x x+6*seed+20<=Brass.score.
Proof.
 intro h.
 assert (t:rank twice x x<=result).
 { eapply Nat.le_trans;[|exact BrassScale.strong].
   eapply Nat.le_trans;[exact (BrassScale.below x x x (Nat.le_refl _))|].
   eapply Nat.le_trans;[exact (rise_rank Fww x (2*seed+2) x Fww_fast h)|].
   pose proof (rise_fast Fww (2*seed+2) Fww_fast (4*seed+5)).
   exact (rise_mono Fww Fww_fast Fww_mono (2*seed+2) x
          (rise Fww (2*seed+2) (4*seed+5)) ltac:(lia)). }
 unfold Brass.score. lia.
Qed.
Definition previous : Prop := ltac:(let T:=type of Summit.Results.summit in exact T).
Theorem brass14 :
 previous /\ achieves Brass.standard elapsed Brass.score /\
 Net.total<Brass.score /\ Brass.score<=elapsed /\
 twice (twice (omega (f 3 7)))<=seed /\
 6*rank twice (2*seed+2) (rank twice (2*seed+2) (4*seed+5))+6*seed+20<=Brass.score /\
 6*rank twice (2*seed+2) (rank twice (2*seed+1) Net.total)+6*seed+20<=Brass.score /\
 (forall x,x<=2*seed+2 -> 6*rank twice x x+6*seed+20<=Brass.score) /\
 Net.total<=rise Fww 9 8 /\
 (forall n d, runs Brass.standard n (Tape.blank A) d -> state d=Z -> n=elapsed).
Proof.
 split;[exact Summit.Results.summit|]. split;[exact Horn.Gap.blank14|].
 split;[exact Horn.Gap.longer|]. split;[exact (proj2 (proj2 Brass.halt))|].
 split;[exact wiki_seed|].
 split;[exact (proj1 (proj2 (proj2 (proj2 BrassScale.blank14))))|].
 split;[exact large_gap|]. split;[exact explicit_limit|].
 split;[exact Limit.bound|exact Brass.unique].
Qed.
Check Summit.Results.summit.
Check BrassScale.blank14.
Check brass14.
Print Assumptions explicit_limit.
Print Assumptions brass14.
