From Valve Require Export Extra.
From Higher Require Import Brass BrassScale.
From Wiki Require Import Scale.

Definition previous : Prop := ltac:(let T:=type of Horn.Results.brass14 in exact T).
Lemma checked l : achieves (norm l) (Runs.elapsed l) (Runs.score l).
Proof.
 destruct (Runs.halt l) as [hz [hs ht]].
 exists (Runs.finish14 l). exact (conj (Runs.normal l) (conj hz hs)).
Qed.
Local Opaque Brass.score Brass.elapsed Runs.elapsed seed rank twice.
Theorem valve :
 previous /\
 achieves bellA (Runs.elapsed false) (Brass.score+1) /\
 achieves chimeA (Runs.elapsed true) Brass.score /\
 Brass.elapsed + 6*rank twice (2*seed+2) (2*seed+2)+17 <= Runs.elapsed false /\
 Runs.elapsed false + 6*rank twice (2*seed+2) (2*seed+2)+11 <= Runs.elapsed true /\
 (forall x,x<=2*seed+2 -> 6*rank twice x x+6*seed+21<=Runs.score false) /\
 (forall l n d, runs (norm l) n (Tape.blank A) d -> state d=Z -> n=Runs.elapsed l).
Proof.
 split;[exact Horn.Results.brass14|]. split;[exact (checked false)|].
 split.
 - pose proof (checked true) as h. unfold Runs.score,Runs.tip in h.
   change (achieves chimeA (Runs.elapsed true) (Brass.score+0)) in h.
   now rewrite Nat.add_0_r in h.
 - split;[exact (proj1 times)|]. split;[exact (proj2 times)|].
   split;[|exact Runs.unique]. intros x hx.
   pose proof (Horn.Results.explicit_limit x hx).
   unfold Runs.score,Runs.tip. lia.
Qed.
Check Horn.Results.brass14.
Check valve.
Print Assumptions checked.
Print Assumptions valve.
