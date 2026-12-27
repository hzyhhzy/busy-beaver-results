From Horn Require Export Bridge.
From Higher Require Export Brass BrassScale.
From Wiki Require Import Scale.

Local Opaque rise Fww rank twice Net.total Brass.seed Brass.result.
Lemma cross x : 8<=x ->
 rank twice (2*x+2) (rank twice (2*x+1) Net.total) <=
 rise Fww (2*x+2) (rise Fww (2*x+2) (4*x+5)).
Proof.
 intro h. apply BrassScale.below.
 eapply Nat.le_trans;[exact (Bridge.relative x h)|].
 exact (rise_mono Fww Fww_fast Fww_mono (2*x+2) x (4*x+5) ltac:(lia)).
Qed.
Lemma next_limit x :
 rank twice (2*x+2) (2*x+2) <=
 rise Fww (2*x+2) (rise Fww (2*x+2) (4*x+5)).
Proof.
 apply BrassScale.below. pose proof (rise_fast Fww (2*x+2) Fww_fast (4*x+5)). lia.
Qed.
Lemma large_gap :
 6*rank twice (2*seed+2) (rank twice (2*seed+1) Net.total)+6*seed+20<=Brass.score.
Proof.
 pose proof (Nat.le_trans _ _ _ (cross _ seed8) BrassScale.strong). unfold Brass.score. lia.
Qed.
Lemma beyond :
 6*rank twice (2*seed+2) (2*seed+2)+6*seed+20<=Brass.score.
Proof.
 pose proof (Nat.le_trans _ _ _ (next_limit seed) BrassScale.strong). unfold Brass.score. lia.
Qed.
Lemma longer : Net.total<Brass.score.
Proof.
 pose proof (Bridge.past _ seed8).
 pose proof BrassScale.lower. unfold Brass.score. lia.
Qed.
Lemma blank14 : achieves Brass.standard elapsed Brass.score.
Proof.
 destruct Brass.halt as [y [z w]].
 exists Brass.finish14. exact (conj Brass.normal (conj y z)).
Qed.
Print Assumptions large_gap.
Print Assumptions beyond.
Print Assumptions longer.
Print Assumptions blank14.
