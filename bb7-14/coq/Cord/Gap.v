From Cord Require Export Bound.

Local Opaque rise Fww Fw Coil.Tables.duration final wiki_once Wiki.Scale.twice.
Lemma many k : k<=Nat.iter 3 wiki_once 7 ->
 4*Nat.iter k Wiki.Scale.twice Coil.Tables.duration+10<=points.
Proof.
 intro h. pose proof (Weave.Gap.below_many 3 7 7 (Nat.le_refl _)).
 pose proof (relative k ltac:(lia)).
 pose proof (below_it Wiki.Scale.twice Fww (fun n=>below_twice n n (Nat.le_refl n))
                  Fww_mono k Coil.Tables.duration _ (Nat.le_refl _)).
 pose proof fourth. unfold points. lia.
Qed.
Lemma longer : Coil.Tables.duration<points.
Proof.
 pose proof (many 0 (Nat.le_0_l _)).
 change (4*Coil.Tables.duration+10<=points) in H. lia.
Qed.
Print Assumptions many.
Print Assumptions longer.
