From Jump Require Export Bill.
From Higher Require Import Upper.

Local Opaque turn inner_time Fww Fw turns13 Shuttle.Tables.count2.
Lemma first_small : inner_time 1 <=384*2^seed13.
Proof.
 unfold seed13. exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (inside 1)).
Qed.
Local Opaque seed13.
Lemma begin_old :
 spent turn Shuttle.Tables.price turns13 seed13+384*2^seed13<=384*2^value13.
Proof. exact (block_bill _ _ _ cycle_bill turns13 seed13). Qed.
Lemma end_old :
 spent turn Shuttle.Tables.price Shuttle.Tables.count2 seed13+384*2^seed13
  <=384*2^Shuttle.Tables.final.
Proof. exact (block_bill _ _ _ cycle_bill Shuttle.Tables.count2 seed13). Qed.
Lemma increasing_old : seed13<=value13 /\ value13<=Shuttle.Tables.final.
Proof.
 assert (e:turns13<=Shuttle.Tables.count2).
 { pose proof (Shuttle.Scale.room_again 0 ltac:(lia)). lia. }
 split.
 - exact (iter_rank _ 2 0 turns13 seed13 Loom.Growth.grow (Nat.le_0_l _)).
 - exact (iter_rank _ 2 turns13 Shuttle.Tables.count2 seed13 Loom.Growth.grow e).
Qed.
Local Opaque value13 Shuttle.Tables.final Shuttle.Tables.price.
Lemma duration_old : Shuttle.Tables.duration <=2^(Shuttle.Tables.final+11).
Proof.
 destruct increasing_old as [a b].
 pose proof first_small. pose proof begin_old. pose proof end_old.
 pose proof (Nat.pow_le_mono_r 2 value13 Shuttle.Tables.final ltac:(lia) b).
 pose proof (Nat.pow_le_mono_r 2 seed13 value13 ltac:(lia) a).
 pose proof (pow_small Shuttle.Tables.final).
 unfold Shuttle.Tables.duration. rewrite Nat.pow_add_r. change (2^11) with 2048. lia.
Qed.
Local Transparent turn.
Lemma extra_bill x : inner_time (x+3)<=384*2^(turn x).
Proof. unfold turn. exact (Nat.le_trans _ _ _ (Nat.le_add_r _ _) (inside (x+3))). Qed.
Local Opaque turn Shuttle.Tables.duration.
Lemma duration_new : duration<=2^(turn final+11).
Proof.
 pose proof exact_gap as h.
 unfold Shuttle.Tables.points,points,final in *.
 pose proof duration_old.
 pose proof (extra_bill Shuttle.Tables.final).
 pose proof (Loom.Growth.grow Shuttle.Tables.final).
 pose proof (Nat.pow_le_mono_r 2 (Shuttle.Tables.final+2) (turn Shuttle.Tables.final) ltac:(lia) H1).
 pose proof (pow_small (turn Shuttle.Tables.final)).
 rewrite Nat.pow_add_r in H2,H |- *. change (2^11) with 2048 in *. change (2^2) with 4 in H2. lia.
Qed.

Lemma time_to_rank n t : 3<=n -> t<=2^(n+11) -> t<=Fw n.
Proof.
 intros hn ht. eapply Nat.le_trans;[|apply Fin3_Fw;assumption].
 eapply Nat.le_trans;[|exact (Nat.lt_le_incl _ _ (fin3 n hn))].
 eapply Nat.le_trans;[exact ht|]. apply Nat.pow_le_mono_r;lia.
Qed.
Lemma old_floor : 3<=Shuttle.Tables.final.
Proof.
 destruct increasing_old. pose proof first_bound. pose proof enough. lia.
Qed.
Lemma new_small : duration<=Fw (turn final).
Proof.
 apply time_to_rank;[pose proof (Loom.Growth.grow final);pose proof old_floor;unfold final in *;lia|exact duration_new].
Qed.
Local Opaque duration.
Lemma after_return k x t :
 3<=x -> t<=2^(x+11) -> k<=S x ->
 2*Nat.iter (S k) (plus k) t<=turn x.
Proof.
 intros h ht e.
 eapply Nat.le_trans;[|exact (turn_large x (S (S x)) ltac:(lia))].
 apply Nat.mul_le_mono_l.
 pose proof (time_to_rank x t h ht).
 assert (start:t<=FwN k (S (S x))).
 { eapply Nat.le_trans;[exact H|].
   eapply Nat.le_trans;[exact (Fw_mono x (S (S x)) ltac:(lia))|].
   exact (rise_rank Fw 0 k (S (S x)) Fw_fast (Nat.le_0_l _)). }
 eapply Nat.le_trans;[|exact (rise_rank Fw (S k) (S(S x)) (S(S x)) Fw_fast ltac:(lia))].
 change (Nat.iter (S k) (plus k) t<=Nat.iter (S(S x)+1) (FwN k) (S(S x))).
 rewrite iter_cat.
 eapply Nat.le_trans;[|apply (iter_rank _ 1 (S k) (S(S x)) _ (rise_fast Fw k Fw_fast));lia].
 exact (below_it _ _ (fun y=>below_plus k y y (Nat.le_refl y))
          (rise_mono Fw Fw_fast Fw_mono k) (S k) t _ start).
Qed.
Lemma direct k : 2*k+7<=Shuttle.Tables.points ->
 4*Nat.iter (S k) (plus k) Shuttle.Tables.duration+7<=points.
Proof.
 unfold Shuttle.Tables.points,points,final. intro h.
 pose proof (after_return k _ _ old_floor duration_old ltac:(lia)). lia.
Qed.
Lemma over_old : Shuttle.Tables.duration<points.
Proof.
 pose proof (time_to_rank _ _ old_floor duration_old).
 pose proof (turn_large Shuttle.Tables.final Shuttle.Tables.final ltac:(lia)).
 pose proof (Fww_big Shuttle.Tables.final). unfold points,final. lia.
Qed.
Definition previous : Prop := ltac:(let T := type of Jump.Results.jump in exact T).
Theorem stronger :
 previous /\ Shuttle.Tables.duration<points /\
 (forall k,2*k+7<=Shuttle.Tables.points ->
     4*Nat.iter (S k) (plus k) Shuttle.Tables.duration+7<=points) /\
 Shuttle.Tables.duration <=2^(Shuttle.Tables.final+11) /\
 duration<=2^(turn final+11).
Proof.
 split;[exact Jump.Results.jump|]. split;[exact over_old|].
 split;[exact direct|]. split;[exact duration_old|exact duration_new].
Qed.
Check Jump.Results.jump.
Check stronger.
Print Assumptions duration_old.
Print Assumptions duration_new.
Print Assumptions after_return.
Print Assumptions direct.
Print Assumptions stronger.
