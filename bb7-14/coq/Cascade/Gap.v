From Cascade Require Export Costs.
Local Opaque turn batch Fww Weave.Tables.duration quantity.
Lemma floor : 4*rise Fww 1 7<=seed.
Proof. exact (extend 0 (7+2) 7 (Nat.le_refl _) ltac:(lia)). Qed.
Lemma stack k j : k<=j ->Nat.iter k batch 7<=Nat.iter j batch 7.
Proof. exact (iter_rank _ _ k j 7 fast_batch2). Qed.
Lemma high x : 4*x<=seed -> 4*rise Fww 2 x<=final.
Proof.
 intro h. eapply Nat.le_trans;[exact (many (x+1) x 7 h)|].
 exact (stack (S(x+1)) quantity ltac:(pose proof lot;lia)).
Qed.
Lemma below k x y : x<=y -> rank twice k x<=rise Fww k y.
Proof.
 apply below_rank;[intro n;exact (below_twice n n (Nat.le_refl _))|exact Fww_mono|exact Fww_fast].
Qed.
Local Opaque rank rise wiki_once seed.
Lemma plain : 8*rank twice 2 (rank twice 1 7)+9<=points.
Proof.
 pose proof (high _ floor). pose proof (below 2 _ _ (below 1 7 7 (Nat.le_refl _))).
 unfold points. lia.
Qed.
Lemma old_floor : 3<=Weave.Tables.final.
Proof.
 pose proof (iter_fast _ _ 8 7 fast_batch2). fold before in H.
 pose proof (four before). unfold Weave.Tables.final. lia.
Qed.
Lemma old_bill : Weave.Tables.duration<=Fww Weave.Tables.final.
Proof.
 exact (Nat.le_trans _ _ _ (time_to_rank _ _ old_floor Weave.Costs.full_bill) (Fww_big _)).
Qed.
Local Transparent batch.
Lemma reach_prev : 4*Weave.Tables.duration<=batch before.
Proof.
 set (x:=Nat.iter 7 batch 7).
 assert (e:batch x=before) by reflexivity.
 assert (h:S(S(S(x+2)))<=before+2) by (pose proof (fast_batch x);lia).
 eapply Nat.le_trans;[|exact (stacked _ _ h)].
 change (4*Weave.Tables.duration<=turn (turn (turn (batch x)))).
 rewrite e. pose proof (four (turn (turn before))).
 pose proof (large (turn before) (turn before) ltac:(lia)).
 pose proof old_bill. unfold Weave.Tables.final in *. lia.
Qed.

Local Opaque batch.
Lemma lifted k : k+9<=quantity ->
 8*Nat.iter k wiki_once Weave.Tables.duration+9<=points.
Proof.
 intro h.
 assert (a:4*Nat.iter k wiki_once Weave.Tables.duration<=final).
 { eapply Nat.le_trans;[|exact (stack (S k+8) quantity ltac:(lia))].
   rewrite (iter_cat batch (S k) 8 7).
   eapply Nat.le_trans;[|exact (many k _ _ reach_prev)].
   apply Nat.mul_le_mono_l. apply below_many. lia. }
 unfold points. lia.
Qed.
Local Opaque twice.
Lemma one : wiki_once 7 <= rise Fww 1 7.
Proof. exact (below_many 1 7 7 (Nat.le_refl _)). Qed.
Local Opaque rank wiki_once.
Lemma gap : 8*Nat.iter (4*wiki_once 7) wiki_once Weave.Tables.duration+9<=points.
Proof. apply lifted. pose proof floor. pose proof lot. pose proof big_seed. pose proof one. lia. Qed.
Lemma longer : Weave.Tables.duration<points.
Proof.
 pose proof (lifted 0 ltac:(pose proof lot;pose proof big_seed;lia)).
 change (8*Weave.Tables.duration+9<=points) in H. lia.
Qed.
Print Assumptions high.
Print Assumptions plain.
Print Assumptions reach_prev.
Print Assumptions lifted.
Print Assumptions gap.
Print Assumptions longer.
