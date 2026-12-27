From Weave Require Export Costs.

Local Opaque turn phase seed batch Fw Fww count1 count2 count3 Coil.Tables.duration.
Lemma include_seed : seed+2<=batch 7.
Proof. exact (lifts 0 7 ltac:(lia)). Qed.
Lemma include_one : first+2<=batch (batch 7).
Proof.
 exact (lifts count1 (batch 7) ltac:(pose proof include_seed;pose proof size1;lia)).
Qed.
Lemma include_two : second+2<=batch (batch (batch 7)).
Proof.
 exact (lifts count2 (batch (batch 7))
    ltac:(pose proof include_one;pose proof size2;pose proof Coil.Costs.room1;lia)).
Qed.
Lemma previous_time : Coil.Tables.duration<=Fww Coil.Tables.final.
Proof.
 destruct Coil.Costs.ordered as [a [b c]].
 pose proof seed_large.
 exact (Nat.le_trans _ _ _ (time_to_rank Coil.Tables.final _ ltac:(lia) Coil.Costs.full_bill)
           (Fww_big _)).
Qed.
Lemma include_total : 4*Coil.Tables.duration<=batch (Nat.iter 3 batch 7).
Proof.
 assert (g:S(S(S count3))<=Nat.iter 3 batch 7+2).
 { change (S(S(S count3))<=batch (batch (batch 7))+2).
   pose proof include_two. pose proof size3. lia. }
 eapply Nat.le_trans;[|exact (stacked _ _ g)].
 pose proof (include_old count3) as h. fold Coil.Tables.final in h.
 pose proof (large (Nat.iter (S count3) turn 7) Coil.Tables.final ltac:(lia)).
 pose proof (four (turn (Nat.iter (S count3) turn 7))).
 pose proof previous_time.
 change (4*Coil.Tables.duration<=turn (turn (Nat.iter (S count3) turn 7))). lia.
Qed.
Local Opaque rise.
Lemma ahead : 4*Nat.iter 4 (rise Fww 1) Coil.Tables.duration<=before.
Proof.
 unfold before. change 8 with (5+3). rewrite (iter_cat batch 5 3 7).
 exact (many 4 Coil.Tables.duration (Nat.iter 3 batch 7) include_total).
Qed.
Local Transparent rise.

Lemma below_many k x y : x<=y -> Nat.iter k wiki_once x<=Nat.iter k (rise Fww 1) y.
Proof.
 assert (q:forall a,wiki_once a<=rise Fww 1 a).
 { intro a. change (wiki_once a<=Nat.iter (a+1) Fww a).
   replace (a+1) with (S a) by lia. apply next_wiki. lia. }
 exact (below_it _ _ q
                     (rise_mono _ Fww_fast Fww_mono 1) k x y).
Qed.
Local Opaque before rise wiki_once twice.
Lemma terminal_gain x : 4*x<=before -> 32*x+12<=points /\
 4*twice (4*x)+8<=points.
Proof.
 intro h. unfold points,final.
 pose proof (large before (4*x) ltac:(lia)). pose proof (below_twice (4*x) (4*x) (Nat.le_refl _)).
 pose proof (four before). lia.
Qed.
Lemma plain :
 32*Nat.iter 8 wiki_once 7+12<=points /\
 4*twice (4*Nat.iter 8 wiki_once 7)+8<=points.
Proof.
 apply terminal_gain. pose proof eight. pose proof (below_many 8 7 7 (Nat.le_refl _)). lia.
Qed.
Lemma gap :
 32*Nat.iter 4 wiki_once Coil.Tables.duration+12<=points /\
 4*twice (4*Nat.iter 4 wiki_once Coil.Tables.duration)+8<=points.
Proof.
 apply terminal_gain. pose proof ahead.
 pose proof (below_many 4 Coil.Tables.duration _ (Nat.le_refl _)). lia.
Qed.
Lemma longer : Coil.Tables.duration<points.
Proof.
 pose proof ahead.
 pose proof (iter_fast _ _ 4 Coil.Tables.duration (rise_fast Fww 1 Fww_fast)).
 pose proof (four before). unfold points,final. lia.
Qed.
Print Assumptions include_total.
Print Assumptions ahead.
Print Assumptions plain.
Print Assumptions gap.
Print Assumptions longer.
