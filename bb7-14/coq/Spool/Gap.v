From Jump Require Export Strong.
From Spool Require Export Blank.

(* An argument increase on a nonzero level increases the number of
   calls, all starting at zero. No monotonicity of the base case is
   needed, only positive growth. *)
Lemma down_mono f g : fast 2 f -> mono g -> forall i,mono (down f g i).
Proof.
 intros fastf mg i. induction i as [|i IH];[exact mg|].
 intros x y le. apply IH. exact (iter_rank _ 2 (x+2) (y+2) 0
                                  (tower_fast f i fastf) ltac:(lia)).
Qed.
Lemma descent_mono : mono descent.
Proof.
 intros x y xy. induction xy as [|y h IH];[lia|].
 eapply Nat.le_trans;[exact IH|].
 exact (down_mono Steps.diag idle strong (fun a b e=>e) y 0
      (tower Steps.diag (S y) 0) (Nat.le_0_l _)).
Qed.
Lemma turn_mono : mono turn.
Proof. intros x y le. apply descent_mono. lia. Qed.
Lemma start_order : seed13<=seed.
Proof. exact (descent_mono 1 2 ltac:(lia)). Qed.
Lemma times4 x : 4*x+2<=turn x.
Proof.
 pose proof (turn_large x x ltac:(lia)). pose proof (twice_big x). lia.
Qed.
Local Opaque seed13 seed14 seed turn Fww Fw inner_time turns13.
Lemma include_old i j x y : i<=j -> x<=y ->
 Nat.iter i turn x <= Nat.iter j turn y.
Proof.
 intros e f. eapply Nat.le_trans;[exact (iter_mono _ turn_mono i _ _ f)|].
 exact (iter_rank _ _ i j y Loom.Growth.grow e).
Qed.
Lemma room0 : 16*seed+10<=before.
Proof. pose proof (times4 seed). pose proof (times4 (turn seed)).
 change (16*seed+10<=turn (turn seed)). lia. Qed.
Lemma enter : 2*Fww (Fww seed13)<=before.
Proof. exact (full 1 2 seed seed13 start_order (Nat.le_refl _)). Qed.
Lemma room1 : turns13+3<=count1.
Proof.
 pose proof room0. pose proof size1. pose proof size13. pose proof start_order. lia.
Qed.
Lemma room2 : 16*value13+10<=middle.
Proof.
 eapply Nat.le_trans;[|exact (include_old (2+turns13) count1 seed seed (ltac:(pose proof room1;lia)) (Nat.le_refl _))].
 rewrite iter_cat.
 pose proof (include_old turns13 turns13 seed13 seed (Nat.le_refl _) start_order).
 pose proof (times4 (Nat.iter turns13 turn seed)).
 pose proof (times4 (turn (Nat.iter turns13 turn seed))).
 change (16*value13+10<=turn (turn (Nat.iter turns13 turn seed))).
 unfold value13. lia.
Qed.
Lemma ordered : seed<=before /\ before<=middle /\ middle<=final.
Proof.
 assert (a:2<=count1) by (pose proof room1;lia).
 assert (b:count1<=count2).
 { pose proof (include_old 2 count1 seed seed a (Nat.le_refl _)).
   change (before<=middle) in H. pose proof size1. pose proof size2. lia. }
 split;[pose proof room0;lia|].
 split;[exact (include_old 2 count1 seed seed a (Nat.le_refl _))|
       exact (include_old count1 count2 seed seed b (Nat.le_refl _))].
Qed.
Local Opaque Shuttle.Tables.count2.
Lemma ahead : Jump.Tables.duration <= Nat.iter (2+Shuttle.Tables.count2) turn seed.
Proof.
 eapply Nat.le_trans;[exact Jump.Strong.new_small|].
 eapply Nat.le_trans;[exact (Fww_big (turn Jump.Tables.final))|].
 eapply Nat.le_trans;[|exact (include_old (2+Shuttle.Tables.count2)
      (2+Shuttle.Tables.count2) seed13 seed (Nat.le_refl _) start_order)].
 change (Fww (turn Jump.Tables.final)<=turn (turn Jump.Tables.final)).
 pose proof (turn_large (turn Jump.Tables.final) (turn Jump.Tables.final) ltac:(lia)). lia.
Qed.
Local Opaque before middle value13 count1 count2 Jump.Tables.duration.
Lemma room3 x : 2*x<=middle -> S x+(2+Shuttle.Tables.count2)<=count2.
Proof.
 intro h. pose proof room2. pose proof size2. pose proof Shuttle.Blank.size2.
 pose proof Jump.Strong.increasing_old. pose proof first_bound. pose proof enough. lia.
Qed.
Local Transparent before middle.
Lemma room4 x : 2*x<=middle -> S x+count1<=count2.
Proof.
 intro h. pose proof size2. pose proof size1.
 pose proof (include_old (2+2) count1 seed seed ltac:(pose proof room1;pose proof lots13;lia) (Nat.le_refl _)).
 change (turn (turn before)<=middle) in H1.
 pose proof (times4 before). pose proof (times4 (turn before)). lia.
Qed.
Local Opaque before middle.
Lemma gap x : 2*x<=middle ->
 4*Nat.iter x twice Jump.Tables.duration+9<=points.
Proof.
 intro h. pose proof (room3 x h).
 assert (q:2*Nat.iter x twice Jump.Tables.duration<=final).
 { eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l.
     eapply Nat.le_trans.
     + exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono x _ _ ahead).
     + exact (iter_rank _ _ x (S x) _ Fww_fast ltac:(lia)).
   - eapply Nat.le_trans.
     + exact (full x (S x) _ _ (Nat.le_refl _) (Nat.le_refl _)).
     + rewrite <-iter_cat. exact (iter_rank _ _ _ _ _ Loom.Growth.grow H). }
 unfold points. lia.
Qed.
Lemma longer : Jump.Tables.duration<points.
Proof. pose proof (gap 0 ltac:(lia)). change (4*Jump.Tables.duration+9<=points) in H. lia. Qed.
Print Assumptions turn_mono.
Print Assumptions ahead.
Print Assumptions gap.
