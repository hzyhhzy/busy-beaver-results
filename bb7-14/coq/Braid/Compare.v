From Braid Require Export Bound.

Local Opaque rise Fww Fw Spool.Tables.duration final wiki_once Wiki.Scale.twice.
Lemma many k : k<=Nat.iter 2 wiki_once 7 ->
 4*Nat.iter k Wiki.Scale.twice Spool.Tables.duration+12<=points.
Proof.
 intro h. pose proof (Weave.Gap.below_many 2 7 7 (Nat.le_refl _)).
 pose proof (relative k ltac:(lia)).
 pose proof (below_it Wiki.Scale.twice Fww (fun n=>below_twice n n (Nat.le_refl n))
                  Fww_mono k Spool.Tables.duration _ (Nat.le_refl _)).
 pose proof three. unfold points. lia.
Qed.
Lemma longer : Spool.Tables.duration<points.
Proof.
 pose proof (many 0 (Nat.le_0_l _)).
 change (4*Spool.Tables.duration+12<=points) in H. lia.
Qed.
Print Assumptions many.
Print Assumptions longer.
