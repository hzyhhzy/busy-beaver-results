From Higher Require Import Core Upper.
From Higher Require Firm.
From Flare Require Import Results.
From Jet Require Compare.
From Wide Require Import Bounds.
From W13 Require Import Rounds.

Local Opaque budget.
Lemma cheap_base : cheap 1 0 add2 c_one.
Proof.
  intro n. unfold c_one,add2.
  replace (0+1*n) with n by lia. replace (0+1*(n+2)) with (n+2) by lia.
  pose proof (before_budget (n+2) n ltac:(lia)).
  pose proof (bud_large n). lia.
Qed.
Lemma low_run n : wait_odd n<=budget (n+1*diag n).
Proof.
  eapply cheap_tail;[lia|exact odd_base_fast|exact cheap_base|unfold add2;intro;lia|].
  intro x. unfold r_one,add2. pose proof (bud_large (1*(x+2))). lia.
Qed.
Lemma strong_diag : fast 2 diag.
Proof. exact diag_fast. Qed.
Local Opaque diag.
Lemma cheap_zero : cheap 2 0 diag v_zero.
Proof.
 intro n. pose proof (low_run n). pose proof (strong_diag n).
 pose proof (bud_large (n+1*diag n)).
 pose proof (bud_mono (0+2*n) (n+1*diag n) ltac:(lia)).
 pose proof (before_budget (0+2*diag n) (n+1*diag n) ltac:(lia)).
 unfold v_zero. lia.
Qed.
Lemma down_floor i n : n+2*i<=down diag idle i n.
Proof.
 revert n. induction i as [|i IH];intro n.
 - change (n+2*0<=n). lia.
 - change (n+2*S i<=down diag idle i (value diag i n)).
   specialize (IH (value diag i n)).
   pose proof (fast_value _ i n strong_diag). lia.
Qed.
Lemma desc_ge i : 2*i<=descend i.
Proof. exact (down_floor i 0). Qed.
Lemma high_run i e : (forall n, e n<=budget (2*n)) ->
  tails diag v_zero e i 0<=budget (3*descend i).
Proof.
 intro H.
 pose proof (cheap_tail 2 diag v_zero idle e ltac:(lia) strong_diag cheap_zero
      (fun n=>Nat.le_refl n) H i 0).
 change (tails diag v_zero e i 0<=budget (i+2*descend i)) in H0.
 eapply Nat.le_trans;[exact H0|]. apply bud_mono. pose proof (desc_ge i). lia.
Qed.
Lemma first_bound i : first_fee i<=budget (3*descend i).
Proof. apply high_run. intro n. unfold one_tail. pose proof (bud_large (2*n)). lia. Qed.
Lemma last_bound i : last_fee i<=budget (3*descend i).
Proof. apply high_run. intro n. unfold no_tail. pose proof (bud_large (2*n)). lia. Qed.
Definition turn (i:nat) := S (descend i).
Definition index k := Nat.iter k turn 3.
Definition level k := descend (index k).
Lemma at_next k : index (S k) = S (level k).
Proof. reflexivity. Qed.
Lemma doubled i : 2*index i<=level i.
Proof. exact (desc_ge _). Qed.

(* Before a call, all preceding work fits in its input budget. *)
Definition before k := 75 + spent turn first_fee k 3.
Definition finish_time k := before k + last_fee (index k).
Local Opaque descend first_fee last_fee.
Lemma before_ok k : before k<=budget (3*index k).
Proof.
 induction k.
 - change (75<=budget 9). pose proof (bud_large 9). lia.
 - change (75+(spent turn first_fee k 3+first_fee (index k))<=budget (3*index (S k))).
   rewrite Nat.add_assoc,at_next. fold (before k).
   pose proof (doubled k).
   pose proof (bud_mono (3*index k) (3*level k) ltac:(lia)).
   pose proof (before_budget (3*S (level k)) (3*level k) ltac:(lia)).
   pose proof (first_bound (index k)). fold (level k) in H2. lia.
Qed.
Lemma complete_bound k : finish_time k<=budget (S(3*level k)).
Proof.
 pose proof (before_ok k). pose proof (doubled k).
 pose proof (bud_mono (3*index k) (3*level k) ltac:(lia)).
 pose proof (last_bound (index k)). fold (level k) in H2.
 pose proof (bud_grow (3*level k)). unfold finish_time. lia.
Qed.
Print Assumptions complete_bound.

Local Opaque FwN Fww middle level.
Lemma budget_lt y : 68<=y -> budget (S(3*y))<Fww (y-2).
Proof.
 intro Hy.
 set (x:=y-2).
 set (g:=FwN 1).
 assert (f:fast 1 g) by exact (rise_fast _ 1 Fw_fast).
 assert (x2:2<=x) by (unfold x;lia).
 assert (e:2*S(3*y)+32<=g (g (g x))).
 { assert (b:forall z, 2*z+1<=g z) by exact (FwN_big 1).
   pose proof (b x). pose proof (b (g x)). pose proof (b (g (g x))).
   unfold x in *. lia. }
 apply Nat.lt_le_trans with (m:=FwN 2 x).
 - change (g (2*S(3*y)+32)<Nat.iter (x+1) g x).
   pose proof (rise_mono _ Fw_fast Fw_mono 1 _ _ e) as h.
   change (g (2*S(3*y)+32)<=g (g (g (g x)))) in h.
   pose proof (f (g (g (g (g x))))).
   pose proof (iter_rank g 1 5 (x+1) x f ltac:(unfold x;lia)) as hi.
   change (g (g (g (g (g x))))<=Nat.iter (x+1) g x) in hi. lia.
 - exact (rise_rank _ _ _ x Fw_fast x2).
Qed.
Local Opaque Jnew Fww FwN.
Lemma same_descend k : descend k = Flare.Pair.descend k.
Proof. reflexivity. Qed.
Lemma at_index k : level k = descend (index k).
Proof. reflexivity. Qed.
Lemma idx_zero : index 0 = 3. Proof. reflexivity. Qed.
Local Transparent Flare.Pair.middle.
Lemma middle0 : Flare.Pair.descend 3 = Flare.Pair.middle.
Proof. unfold Flare.Pair.middle;reflexivity. Qed.
Local Opaque Flare.Pair.middle Flare.Pair.descend.
Lemma initial_num : level 0 = middle.
Proof. rewrite at_index,idx_zero,same_descend. exact middle0. Qed.
Lemma level_initial : 130<=level 0.
Proof. rewrite initial_num. pose proof mid_bound. pose proof roomy. lia. Qed.
Lemma level_grows k : 2*(level k+1)<=level (S k).
Proof.
 pose proof (doubled (S k)). rewrite at_next in H. lia.
Qed.
Lemma levels_large k : 130<=level k.
Proof. induction k;[exact level_initial|pose proof (level_grows k);lia]. Qed.
Lemma under_previous k : finish_time k<Fww (level k-2).
Proof.
 eapply Nat.le_lt_trans;[exact (complete_bound k)|].
 apply budget_lt. pose proof (levels_large k). lia.
Qed.
Lemma following k : 2*Fww (level k-1)+2<=level (S k).
Proof.
 rewrite (at_index (S k)).
 rewrite at_next.
 replace (S (level k)) with (S(S(level k-1))) by (pose proof (levels_large k);lia).
 rewrite same_descend. exact (diagonal_again _).
Qed.
Lemma advanced k t : t<=finish_time k ->
   2*Wiki.Scale.plus (level k-2) (64+4*t)+2<=level (S k).
Proof.
 intro Ht. pose proof (levels_large k).
 eapply Nat.le_trans;[|exact (following k)].
 apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
 eapply Nat.le_trans;[apply Wiki.Scale.below_plus;apply Nat.le_refl|].
 replace (level k-1) with ((level k-2)+1) by lia.
 apply extra_level;[lia|]. exact (Nat.le_lt_trans _ _ _ Ht (under_previous k)).
Qed.
Lemma takes_all k : 2*finish_time k+2<=level (S k).
Proof.
 eapply Nat.le_trans;[|exact (following k)].
 apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
 eapply Nat.le_trans;[apply Nat.lt_le_incl;exact (under_previous k)|].
 apply Fww_mono. lia.
Qed.
Print Assumptions under_previous.
Print Assumptions following.
Print Assumptions advanced.
