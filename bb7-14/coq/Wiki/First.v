From Eleven Require Import Results.
From Wiki Require Export Scale.

Lemma strict_succ g h : (forall x,g x<=h x) -> fast 1 h -> mono h ->
   forall x, Nat.iter x g x+1<=Nat.iter (x+1) h x.
Proof.
 intros Le F M x. rewrite (Nat.add_1_r x).
 apply Nat.le_trans with (Nat.iter x h x+1).
 - apply Nat.add_le_mono_r. exact (below_it g h Le M x x x (Nat.le_refl _)).
 - exact (F _).
Qed.
Lemma strict_rank i x : f (S i) x+1<=Fin (S i) x.
Proof.
 exact (strict_succ (f i) (Fin i) (fun n=>below_nat i n n (Nat.le_refl n))
     (rise_fast _ i succ_fast) (rise_mono _ succ_fast succ_mono i) x).
Qed.
Lemma strict_five : omega 5+1<=boost.
Proof. exact (strict_rank 4 5). Qed.

Lemma seed_wiki k b : k<=Fw 64 -> k+1<=b ->
   next k<=Nat.iter b Fw 64.
Proof.
 intros H L. change (Nat.iter k omega k<=Nat.iter b Fw 64).
 eapply Nat.le_trans; [exact (below_it omega Fw below_omega Fw_mono k _ _ H)|].
 rewrite iter_shift. change (Nat.iter (S k) Fw 64<=Nat.iter b Fw 64).
 apply (iter_rank _ 1);[exact Fw_fast|lia].
Qed.
Local Opaque omega boost next two bound payout total_time Fw.
Lemma seed_new : next (omega 5)<=Nat.iter boost Fw 64.
Proof.
 apply seed_wiki;[|exact strict_five].
 eapply Nat.le_trans; [apply below_omega|apply Fw_mono;lia].
Qed.
Lemma floor11 : 4*next (two (two (next (omega 5))))+8<=payout.
Proof.
 apply Nat.le_trans with (4*V1 (bound boost)+8);[|exact min_value].
 apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l. apply below_next.
 exact (below_two _ _ (below_two _ _ seed_new)).
Qed.
Lemma reference11 t : 64+4*t<=bound 2579 ->
   4*next (64+4*t)+8<=payout.
Proof.
 intro H. eapply Nat.le_trans;[|exact (gain t H)].
 apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l. apply below_next. apply Nat.le_refl.
Qed.
Theorem eleven_wiki : exists t s,
  achieves listed t s /\ achieves emberG total_time payout /\
  achieves emberJ total_time payout /\
  s<=t /\ t<payout /\
  4*next (64+4*t)+8<=payout /\
  4*next (two (two (next (omega 5))))+8<=payout /\ payout<total_time.
Proof.
 destruct public_old as [t [s [E [D C]]]]. exists t,s.
 split;[exact E|]. split;[exact (new_run false)|]. split;[exact (new_run true)|].
 split;[exact D|]. split;[exact (beats _ (gain _ C))|].
 split;[exact (reference11 _ C)|]. split;[exact floor11|exact enough_time].
Qed.
Check eleven_wiki.
Print Assumptions floor11.
Print Assumptions eleven_wiki.
