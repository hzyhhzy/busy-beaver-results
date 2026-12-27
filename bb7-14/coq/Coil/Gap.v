From Coil Require Export Costs.

Local Opaque seed13 Spool.Tables.seed seed phase turn Fww Fw count1 count2 count3
 Spool.Tables.count1 Spool.Tables.count2 Spool.Tables.duration.

Lemma ahead : Spool.Tables.duration <= Nat.iter (S Spool.Tables.count2) phase seed.
Proof.
 pose proof Spool.Gap.ordered as [a [b c]].
 pose proof Spool.Gap.start_order. pose proof first_bound. pose proof enough.
 eapply Nat.le_trans;[exact (time_to_rank Spool.Tables.final _ ltac:(lia) Spool.Results.full_bill)|].
 eapply Nat.le_trans;[exact (Fww_big Spool.Tables.final)|].
 eapply Nat.le_trans;[|exact (phase_mono _ _ (included Spool.Tables.count2))].
 change (Fww Spool.Tables.final<=phase Spool.Tables.final).
 pose proof (larger Spool.Tables.final Spool.Tables.final ltac:(lia)). lia.
Qed.
Lemma first_gain : 4*Spool.Tables.before+2<=first.
Proof. exact (gain4 2 count1 ltac:(pose proof size1;pose proof seed_large;lia)). Qed.
Lemma second_gain : 4*Spool.Tables.middle+2<=second.
Proof.
 exact (gain4 Spool.Tables.count1 count2 ltac:(pose proof first_gain;
             pose proof Spool.Blank.size1;pose proof size2;pose proof Spool.Gap.room0;lia)).
Qed.
Local Opaque first second Spool.Tables.before Spool.Tables.middle.
Lemma room3 x : 4*x<=second -> S x+S Spool.Tables.count2<=count3.
Proof.
 intro h. pose proof second_gain. pose proof size3. pose proof Spool.Blank.size2.
 pose proof Spool.Gap.ordered as [a [b c]]. pose proof seed_factor. lia.
Qed.
Lemma gap x : 4*x<=second ->
 4*Nat.iter x twice Spool.Tables.duration+14<=points.
Proof.
 intro h. pose proof (room3 x h).
 assert (q:2*Nat.iter x twice Spool.Tables.duration<=final).
 { eapply Nat.le_trans;[|exact (lift _ _ H)].
   rewrite iter_cat.
   eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l.
     eapply Nat.le_trans;[exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono x _ _ ahead)|].
     exact (iter_rank _ _ x (S x) _ Fww_fast ltac:(lia)).
   - eapply Nat.le_trans.
     + exact (full x (S x) _ _ (Nat.le_refl _) (Nat.le_refl _)).
     + exact (below_it _ _ old_incl phase_mono (S x) _ _ (Nat.le_refl _)). }
 unfold points. lia.
Qed.
Lemma longer : Spool.Tables.duration<points.
Proof. pose proof (gap 0 ltac:(lia)). change (4*Spool.Tables.duration+14<=points) in H. lia. Qed.
Print Assumptions ahead.
Print Assumptions second_gain.
Print Assumptions gap.
