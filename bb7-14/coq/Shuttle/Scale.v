From Loom Require Export Results.
From Shuttle Require Export Blank.

Local Opaque Fw Fww turn seed13 turns13 turns14 inner_time pay count2.
Lemma seed_budget : seed13+inner_time 3+16*seed14 <= Fww seed13.
Proof.
 pose proof first_bound. pose proof enough.
 unfold seed14. exact (climb 3 seed13 ltac:(lia)).
Qed.

(* Count every step of the previous fourteen-state table, including
   initialisation, the repeated turns, and the final transition. *)
Local Opaque seed14.
Definition prefix := 86 + inner_time 3 + (6*seed14+27)+14.
Lemma budget : prefix+512+32*0<=Fww seed13.
Proof.
 pose proof first_bound. pose proof enough. pose proof seed_budget.
 unfold prefix. lia.
Qed.
Lemma upper14 : time14 <= Nat.iter (2*turns14+1) Fww seed13.
Proof.
 pose proof (loop_bound _ _ _ budget turns14) as h.
 rewrite iter_cat.
 change (time14<=Nat.iter (2*turns14) Fww (Fww seed13)).
 unfold time14,fees. unfold prefix in h. lia.
Qed.

Lemma reserve : 2*Fww seed13<=value13.
Proof.
 exact (full 0 turns13 seed13 seed13 (Nat.le_refl _) ltac:(pose proof lots13;lia)).
Qed.
Local Opaque value13 time14.
Lemma room x : 2*x<=value13 -> x+(2*turns14+1)<=count2.
Proof.
 intro h. pose proof size2. pose proof size14.
 pose proof reserve. pose proof seed_budget.
 pose proof first_bound. pose proof enough. lia.
Qed.
Lemma room_again x : 2*x<=value13 -> S x+turns13<=count2.
Proof.
 intro h. pose proof (room x h). pose proof much_more. lia.
Qed.

Lemma gap x : 2*x<=value13 ->
 4*Nat.iter x twice time14+9<=points.
Proof.
 intro h.
 assert (q:2*Nat.iter x twice time14<=final).
 { eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l.
     exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono x _ _ upper14).
   - rewrite <-iter_cat.
     replace (x+(2*turns14+1)) with (S(x+2*turns14)) by lia.
     exact (full (x+2*turns14) count2 seed13 seed13 (Nat.le_refl _) ltac:(pose proof (room x h);lia)). }
 unfold points. lia.
Qed.
Local Transparent value13.
Lemma twice_once x : 2*x<=value13 -> 4*wiki_once x+9<=points.
Proof.
 intro h.
 assert (q:2*wiki_once x<=final).
 { eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l. exact (next_wiki x x (Nat.le_refl _)).
   - assert (e:count2=(count2-turns13)+turns13) by (pose proof (room_again x h);lia).
     unfold final. rewrite e,iter_cat.
     exact (full x (count2-turns13) value13 x ltac:(lia) ltac:(pose proof (room_again x h);lia)). }
 unfold points. lia.
Qed.
Local Opaque value13.
Lemma time_gap : time14<points.
Proof.
 pose proof (gap 0 ltac:(lia)). change (4*time14+9<=points) in H. lia.
Qed.
Local Opaque wiki_once omega.
Lemma cross : 4*Nat.iter (wiki_once (omega 6)) twice time14+9<=points.
Proof. exact (gap _ (top13 _ (below_omega 6))). Qed.
Lemma double : 4*wiki_once (wiki_once (omega 6))+9<=points.
Proof. exact (twice_once _ (top13 _ (below_omega 6))). Qed.
Lemma numeric : 4*wiki_once (wiki_once (2^22))+9<=points.
Proof. exact (twice_once _ (top13 _ finite_big)). Qed.
Print Assumptions upper14.
Print Assumptions gap.
Print Assumptions twice_once.
Print Assumptions time_gap.
Print Assumptions cross.
Print Assumptions double.
Print Assumptions numeric.
