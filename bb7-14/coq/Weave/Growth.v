From Coil Require Export Results.
From Weave Require Export Blank.

Lemma ret_large k : descend k + 2 <= ret k.
Proof.
 unfold descend,ret.
 assert (h:forall i a b,a+2<=b ->
    down diag3 idle i a + 2<=down diag3 idle i b).
 { intros i. induction i as [|i IH];intros a b e;[exact e|].
   apply IH. change (Nat.iter (a+2) (tower diag3 i) 0 +2 <= Nat.iter (b+2) (tower diag3 i) 0).
   eapply Nat.le_trans;[exact (tower_fast _ i fast3 _)|].
   exact (iter_rank _ _ (S (a+2)) (b+2) 0 (tower_fast _ i fast3) ltac:(lia)). }
 apply h. pose proof (tower_start _ k fast3). lia.
Qed.
Lemma dominates_phase x n : x+2<=n -> phase x+2<=turn n.
Proof.
 intro e. eapply Nat.le_trans;[|exact (ret_large (n+2))].
 unfold phase. apply Nat.add_le_mono_r. exact (desc_mono (x+4) (n+2) ltac:(lia)).
Qed.
Lemma start_seed : seed+2<=turn 7.
Proof.
 eapply Nat.le_trans;[|exact (ret_large (7+2))].
 apply Nat.add_le_mono_r. exact (desc_mono 2 (7+2) ltac:(lia)).
Qed.
Lemma large n x : x<=n+1 -> 2*Fww x<=turn n.
Proof.
 intro h. eapply Nat.le_trans;[|exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (ret_large (n+2)))].
 eapply Nat.le_trans;[|exact (down_ge (n+2) 0)].
 replace (n+2) with (S(S n)) by lia.
 eapply Nat.le_trans;[|exact (Loom.Growth.first_step _ idle Loom.Growth.strong (fun j=>Nat.le_refl _) (S n) 0)].
 exact (tower_diag _ _ Loom.Growth.strong Fw_fast Loom.Growth.dom x (S(S n)) 0 ltac:(lia)).
Qed.
Lemma four n : 4*n+2<=turn n.
Proof. pose proof (large n n ltac:(lia)). pose proof (twice_big n). lia. Qed.
Lemma fast_turn : fast 2 turn.
Proof. intro n. pose proof (four n). lia. Qed.

Local Opaque seed turn phase Fww.
Lemma include_old k : Nat.iter k phase seed+2<=Nat.iter (S k) turn 7.
Proof.
 induction k as [|k IH];[exact start_seed|].
 exact (dominates_phase _ _ IH).
Qed.
Lemma stacked k j : k<=j -> Nat.iter k turn 7<=Nat.iter j turn 7.
Proof. exact (iter_rank _ _ _ _ _ fast_turn). Qed.
Lemma lifts k n : k<=n+1 -> Nat.iter k phase seed+2<=batch n.
Proof.
 intro h. exact (Nat.le_trans _ _ _ (include_old k) (stacked (S k) (n+2) ltac:(lia))).
Qed.
Lemma count_iter k : 4*k+7<=Nat.iter k turn 7.
Proof.
 induction k;[reflexivity|].
 change (4*S k+7<=turn (Nat.iter k turn 7)).
 pose proof (four (Nat.iter k turn 7)). lia.
Qed.
Lemma fast_batch n : 4*n+15<=batch n.
Proof. pose proof (count_iter (n+2)). unfold batch. lia. Qed.
Lemma fast_batch2 : fast 2 batch.
Proof. intro n. pose proof (fast_batch n). lia. Qed.

Lemma run_lower k x n : x<=n -> Nat.iter k Fww x<=Nat.iter k turn n.
Proof.
 intro h. induction k as [|k IH];[assumption|].
 change (Fww (Nat.iter k Fww x)<=turn (Nat.iter k turn n)).
 pose proof (large (Nat.iter k turn n) (Nat.iter k Fww x) ltac:(lia)). lia.
Qed.
Lemma extend k j x : x<=Nat.iter k turn 7 -> S(x+1)+k<=j ->
 4*rise Fww 1 x<=Nat.iter j turn 7.
Proof.
 intros h e. eapply Nat.le_trans;[|exact (stacked _ _ e)].
 rewrite iter_cat.
 pose proof (run_lower (x+1) _ _ h).
 pose proof (four (Nat.iter (x+1) turn (Nat.iter k turn 7))).
 change (4*Nat.iter (x+1) Fww x<=turn (Nat.iter (x+1) turn (Nat.iter k turn 7))). lia.
Qed.
Lemma next n x : 4*x<=batch n -> 4*rise Fww 1 x<=batch (batch n).
Proof.
 intro h. apply (extend (n+2) _ x).
 - change (x<=batch n). lia.
 - pose proof (fast_batch n). lia.
Qed.
Lemma many k x n : 4*x<=batch n ->
  4*Nat.iter k (rise Fww 1) x<=Nat.iter (S k) batch n.
Proof.
 intro h. induction k as [|k IH];[exact h|].
 exact (next _ _ IH).
Qed.
Local Opaque rise batch.
Lemma eight : 4*Nat.iter 8 (rise Fww 1) 7<=before.
Proof.
 pose proof (extend 0 (7+2) 7 (Nat.le_refl 7) ltac:(lia)).
 change (4*rise Fww 1 (Nat.iter 7 (rise Fww 1) 7)<=before).
 rewrite <- (iter_shift (rise Fww 1) 7 7). exact (many 7 _ 7 H).
Qed.
Print Assumptions large.
Print Assumptions lifts.
Print Assumptions extend.
Print Assumptions eight.
