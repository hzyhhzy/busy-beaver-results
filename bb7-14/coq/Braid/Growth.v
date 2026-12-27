From Braid Require Export Blank.
Lemma large n : 2*Fww n+2<=turn n.
Proof.
 unfold turn. replace (n+2) with (S(S n)) by lia.
 exact (Flare.Scale.diagonal_again n).
Qed.
Lemma grow n : 4*n+4<=turn n.
Proof. pose proof (large n). pose proof (Loom.Prices.twice_big n). lia. Qed.
Lemma fast_turn : Levels.fast 2 turn.
Proof. intro n. pose proof (grow n). lia. Qed.
Lemma begin_eq f : f 0=2 -> down f idle 2 0=f (f (f 0)).
Proof.
 intro e. change (chain f 1 (f 0)=f (f (f 0))). rewrite e at 1. reflexivity.
Qed.
Lemma d0 : diag 0=2. Proof. reflexivity. Qed.
Lemma d2 : diag 2=8. Proof. reflexivity. Qed.
Local Opaque diag.
Lemma start_value : seed=diag 8.
Proof. unfold seed,descend. rewrite (begin_eq _ d0),d0,d2. reflexivity. Qed.
Local Transparent diag.
Lemma diagonal x n : x+2<=n -> 2*Fw x+2<=diag n.
Proof. exact (Flare.Grow.diagonal x n). Qed.
Local Opaque diag.
Lemma start_growth : 2*Fw 6+2<=seed.
Proof. rewrite start_value. exact (diagonal 6 8 ltac:(lia)). Qed.
Local Opaque seed turn Fw Fww.
Lemma room : 2050<=seed.
Proof. pose proof start_growth. pose proof Loom.Growth.enough. lia. Qed.
Definition width i:=Nat.iter i turn seed.
Lemma first_step i : width (S i)=turn (width i).
Proof. reflexivity. Qed.
Lemma level0 : width 0=seed.
Proof. reflexivity. Qed.
Lemma good_width i : good (width i).
Proof. destruct i;[exact seed_good|apply turn_good]. Qed.
Lemma lifted i j : i<=j -> width i<=width j.
Proof. exact (iter_rank _ _ i j seed fast_turn). Qed.
Lemma enough i : 6*i+18<=width i.
Proof.
 induction i;[rewrite level0;pose proof room;lia|].
 rewrite first_step. pose proof (grow (width i)). lia.
Qed.
Lemma iterations k i x : 2*x+2<=width i ->
 2*Nat.iter k Fww x+2<=width (k+i).
Proof.
 intro h. induction k as [|k IH];[assumption|].
 rewrite Nat.add_succ_l, first_step.
 pose proof (large (width (k+i))).
 pose proof (Fww_mono (Nat.iter k Fww x) (width (k+i)) ltac:(lia)).
 change (2*Fww (Nat.iter k Fww x)+2<=turn (width (k+i))). lia.
Qed.
Lemma next i x : 2*x+2<=width i ->
 2*rise Fww 1 x+2<=after (width i).
Proof.
 intro h. eapply Nat.le_trans;[exact (iterations (x+1) i x h)|].
 apply (lifted _ (count0 (width i))).
 pose proof (size _ (good_width i)). pose proof (enough i). lia.
Qed.
Lemma batch0 : seed=width 0.
Proof. reflexivity. Qed.
Lemma batch1 : first=width (S (count0 seed)).
Proof. reflexivity. Qed.
Lemma batch2 : second=width (S (count0 first)).
Proof. reflexivity. Qed.
Lemma batch3 : final=width (count0 second).
Proof. reflexivity. Qed.
Local Opaque width count0 after.
Lemma amplifier i n x : n=width i -> 2*x+2<=n -> 2*rise Fww 1 x+2<=batch n.
Proof.
 intros e h. rewrite e in h |- *. pose proof (next _ _ h).
 unfold batch. pose proof (grow (after (width i))). lia.
Qed.

Lemma last_amp i n x : n=width i -> 2*x+2<=n -> 2*rise Fww 1 x+2<=after n.
Proof. intros e h. subst n. apply next. exact h. Qed.
Local Opaque rise first second final.
Lemma one : 2*rise Fww 1 (Fw 6)+2<=first.
Proof. exact (amplifier _ _ _ batch0 start_growth). Qed.
Lemma two : 2*Nat.iter 2 (rise Fww 1) (Fw 6)+2<=second.
Proof. exact (amplifier _ _ _ batch1 one). Qed.
Lemma three : 2*Nat.iter 3 (rise Fww 1) (Fw 6)+2<=final.
Proof. exact (last_amp _ _ _ batch2 two). Qed.
Local Opaque wiki_once omega.
Lemma plain : 4*Nat.iter 3 wiki_once (omega 6)+12<=points.
Proof.
 pose proof three. pose proof (Weave.Gap.below_many 3 _ _ (below_omega 6)).
 unfold points. lia.
Qed.
Print Assumptions large.
Print Assumptions start_growth.
Print Assumptions three.
Print Assumptions plain.
