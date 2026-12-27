From Twelve Require Export Bounds.

(* Locate the two boundary indices without expanding even the smaller one. *)
Lemma seed0 : baseD 0 0 = 4. Proof. reflexivity. Qed.
Lemma seed1 : baseD 1 0 = 7. Proof. reflexivity. Qed.
Local Opaque Odd.
Lemma right_formula : boundary 0=Odd 4 0+9.
Proof.
  unfold boundary,first,jump. change (evenD 0 (1+0) 0) with (baseD 0 (baseD 0 0)).
  rewrite seed0. unfold baseD. rewrite !Nat.add_0_r.
  generalize (Odd 4 0). intros. lia.
Qed.
Lemma left_formula : boundary 1=evenD 1 1 (evenD 1 1 0)+5.
Proof.
  unfold boundary,first,jump,evenD. change (1+1) with (S 1). rewrite at_zero.
  generalize (tower (baseD 1) 1 (tower (baseD 1) 1 0)). intros. lia.
Qed.
Lemma inner_formula : evenD 1 1 0 = Odd 8 0+10.
Proof.
  unfold evenD. rewrite at_zero. cbn [tower]. rewrite seed1. unfold baseD. change (7+1) with 8.
  generalize (Odd 8 0). intros. lia.
Qed.
Lemma finite_odd i x : S (S i) <= x -> 6<=x -> Odd i 0+14 <= Fw x.
Proof.
  intros Hix Hx.
  pose proof (odd_upper i 0) as U.
  change (Odd i 0 + 2 <= Fin (S i) 2) in U.
  eapply Nat.le_trans; [|exact (rise_rank S (S (S i)) x x succ_fast Hix)].
  eapply Nat.le_trans with (m:=Fin (S i) (Fin (S i) x)).
  - pose proof (rise_mono S succ_fast succ_mono (S i) 2 x ltac:(lia)).
    pose proof (fin_big (S i) x ltac:(lia)).
    pose proof (fin_big (S i) (Fin (S i) x) ltac:(lia)). unfold Fin in *. lia.
  - exact (iter_rank _ 1 2 (x+1) x (rise_fast S (S i) succ_fast) ltac:(lia)).
Qed.
Lemma inc_V x : FwN 1 x + 1 <= FwN 1 (x+1).
Proof.
  change (Nat.iter (x+1) Fw x+1<= Nat.iter (x+1+1) Fw (x+1)).
  rewrite (Nat.add_1_r (x+1)).
  eapply Nat.le_trans; [exact (Fw_fast _)|].
  apply Fw_mono. apply iter_mono; [exact Fw_mono|lia].
Qed.

Local Opaque first evenD.
Lemma low_gen n m z : n<=m -> 0<m -> 2*m<=z -> n<z.
Proof. intros. lia. Qed.
Lemma twice (f:nat->nat) : rise f 1 1 = f (f 1).
Proof. reflexivity. Qed.
Lemma small_input : Fww 1 < boundary 0.
Proof.
  unfold Fww,FwN,boundary. rewrite twice,Nat.add_0_r.
  assert (f1 : Fw 1 = 3) by reflexivity. rewrite f1.
  apply (low_gen (Fin 3 3) (Fin 3 7) (first 0)).
  - exact (rise_mono S succ_fast succ_mono 3 3 7 ltac:(lia)).
  - exact (Nat.lt_le_trans _ _ _ (Nat.lt_0_succ 14) (fin_big 3 7 ltac:(lia))).
  - exact first_right.
Qed.
Lemma small_output : boundary 0 <= Fw 7.
Proof.
  rewrite right_formula. eapply Nat.le_trans; [|apply finite_odd with (i:=4); lia].
  apply Nat.add_le_mono_l. lia.
Qed.

Lemma fw2 : Fw 2 = 23. Proof. reflexivity. Qed.
Lemma thrice (f:nat->nat) : rise f 1 2 = f (f (f 2)).
Proof. reflexivity. Qed.
Local Opaque Fw.
Lemma base_gap : Fw 10+1<= FwN 1 2.
Proof.
  unfold FwN. rewrite thrice,fw2.
  eapply Nat.le_trans; [|exact (Fw_fast (Fw 23))].
  apply Nat.add_le_mono_r. apply Fw_mono. lia.
Qed.
Lemma big_input : FwN 1 (Fw 7)<boundary 1.
Proof.
  unfold boundary. rewrite Nat.add_1_r. apply Nat.lt_succ_r. eapply Nat.le_trans; [apply double_enough|].
  exact first_left.
Qed.
Lemma big_output : boundary 1 <= FwN 1 (FwN 1 2).
Proof.
  assert (start:evenD 1 1 0+4<=Fw 10).
  { rewrite inner_formula. rewrite <- Nat.add_assoc. exact (finite_odd 8 10 ltac:(lia) ltac:(lia)). }
  rewrite left_formula.
  replace 5 with (4+1) by reflexivity. rewrite Nat.add_assoc.
  eapply Nat.le_trans; [|apply (rise_mono _ Fw_fast Fw_mono 1 _ _ base_gap)].
  eapply Nat.le_trans; [|apply inc_V].
  apply Nat.add_le_mono_r. apply shift_even; [lia|exact start].
Qed.
Lemma separation : boundary 0 <= FwN 1 2 /\ FwN 1 2 < boundary 1.
Proof.
  split.
  - eapply Nat.le_trans; [exact small_output|].
    eapply Nat.le_trans; [|exact base_gap].
    eapply Nat.le_trans; [|apply Nat.le_add_r]. apply Fw_mono. lia.
  - eapply Nat.le_lt_trans; [|exact big_input].
    apply (rise_mono _ Fw_fast Fw_mono 1).
    exact (Nat.le_trans 2 15 _ (ltac:(change (2<=15); lia)) (Fw_big 7)).
Qed.

Lemma sandwich d x y : d<=1 -> x<boundary d -> boundary d<=y ->
  4*Fww x < result d /\ result d < total d /\ total d < Fww y.
Proof.
  intros Hd Hx Hy. destruct (adjacent _ Hd) as [A1 [A2 A3]].
  split.
  - eapply Nat.le_lt_trans; [|exact A1]. apply Nat.mul_le_mono_l,Fww_mono. lia.
  - split; [assumption|]. eapply Nat.lt_le_trans; [exact A3|]. apply Fww_mono. exact Hy.
Qed.
Lemma vs_next x t : t<Fww x -> FwN x t <= Fww (x+1).
Proof.
  intro Lt.
  eapply Nat.le_trans with (m:=FwN x (FwN x (x+1))).
  - apply (rise_mono _ Fw_fast Fw_mono x).
    eapply Nat.le_trans; [apply Nat.lt_le_incl; exact Lt|].
    apply (rise_mono _ Fw_fast Fw_mono x). lia.
  - unfold Fww. rewrite (Nat.add_1_r x) at 2.
    exact (iter_rank _ 1 2 (x+1+1) (x+1) (rise_fast _ x Fw_fast) ltac:(lia)).
Qed.
Lemma midpoint : FwN 1 2+1 <= FwN 1 (Fw 7).
Proof.
  eapply Nat.le_trans; [apply inc_V|]. apply (rise_mono _ Fw_fast Fw_mono 1).
  exact (Nat.le_trans 3 15 _ ltac:(lia) (Fw_big 7)).
Qed.
Lemma right_interval :
  4*Fww (Fww 1) < result 0 /\ result 0 < total 0 /\ total 0 < Fww (FwN 1 2).
Proof.
  exact (sandwich 0 _ _ ltac:(lia) small_input (proj1 separation)).
Qed.
Lemma left_interval :
  4*Fww (FwN 1 (Fw 7)) < result 1 /\ result 1 < total 1 /\
  total 1 < Fww (FwN 1 (FwN 1 2)).
Proof.
  exact (sandwich 1 _ _ ltac:(lia) big_input big_output).
Qed.
Theorem gap12 : 4*FwN (FwN 1 2) (total 0) < result 1.
Proof.
  eapply Nat.le_lt_trans; [|exact (proj1 left_interval)].
  apply Nat.mul_le_mono_l. eapply Nat.le_trans;
    [exact (vs_next _ _ (proj2 (proj2 right_interval)))|exact (Fww_mono _ _ midpoint)].
Qed.

Lemma iter23 (f:nat->nat) : fast 1 f -> f (f 2) <= Nat.iter 3 f 2.
Proof. intro Hf. exact (iter_rank _ 1 2 3 2 Hf ltac:(lia)). Qed.
Lemma sandwich1 (f:nat->nat) : f (f 1) = Nat.iter (1+1) f 1.
Proof. reflexivity. Qed.
Lemma q2bound : FwN 1 (FwN 1 2) <= Fww 2.
Proof.
  unfold Fww. change (FwN 2 2) with (Nat.iter 3 (FwN 1) 2).
  exact (iter23 _ (rise_fast _ 1 Fw_fast)).
Qed.

(* Q(x)=Fww x. All times and scores lie strictly between Q^2(1) and
   Q^2(2), and thus between F_(omega*2+1)(1) and F_(omega*2+1)(2). *)
Theorem locate :
  achieves surgeRN (total 0) (result 0) /\
  achieves surgeN (total 1) (result 1) /\
  4*Fww1 1 < result 0 /\ result 0 < total 0 /\
  total 0 < Fww (FwN 1 2) /\
  4*FwN (FwN 1 2) (total 0) < result 1 /\
  4*Fww (FwN 1 (Fw 7)) < result 1 /\ result 1 < total 1 /\
  total 1 < Fww (FwN 1 (FwN 1 2)) /\
  Fww (FwN 1 (FwN 1 2)) <= Fww (Fww 2) /\ Fww (Fww 2) <= Fww1 2.
Proof.
  split; [exact surge_right|]. split; [exact surge_left|].
  unfold Fww1. rewrite <- (sandwich1 Fww). split; [exact (proj1 right_interval)|].
  split; [exact (size 0)|]. split; [exact (proj2 (proj2 right_interval))|].
  split; [exact gap12|]. split; [exact (proj1 left_interval)|].
  split; [exact (size 1)|]. split; [exact (proj2 (proj2 left_interval))|].
  split; [exact (Fww_mono _ _ q2bound)|].
  exact (iter23 _ Fww_fast).
Qed.

(* Joint audit, including the original runtime. *)
Check twelve.
Check adjacent.
Check locate.
Print Assumptions twelve.
Print Assumptions adjacent.
Print Assumptions gap12.
Print Assumptions locate.
