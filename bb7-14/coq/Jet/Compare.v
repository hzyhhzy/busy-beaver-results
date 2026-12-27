From Higher Require Import Core.
From Flare Require Import Results.
From Jet Require Pair.

(* In the variant every 00 call spends two more steps on entry. *)
Definition loss (i:nat) := match i with 0=>2 | S _=>0 end.
Definition slack (i:nat) := match i with 0=>0 | S _=>2 end.
Definition saved (f c d:nat->nat) a := forall n,
 c n+2*f n<=d n+2*n+a.
Lemma saved_seq f c d a : saved f c d a -> forall k n,
 spent f c k n+2*Nat.iter k f n<=spent f d k n+2*n+a*k.
Proof.
 intros H k. induction k;intro n.
 - change (0+2*n<=0+2*n+a*0). lia.
 - specialize (IHk n). specialize (H (Nat.iter k f n)).
   change (spent f c k n + c (Nat.iter k f n) + 2*f (Nat.iter k f n) <=
           spent f d k n + d (Nat.iter k f n) + 2*n + a*S k).
   rewrite Nat.mul_succ_r. lia.
Qed.
Lemma saved_batch f c d i :
 saved (chain f i) (costs f c i) (Jet.Return.costs f d i) (loss i) ->
 forall n, spent0 (chain f i) (costs f c i) n + 2*value f i n <=
 Jet.Return.spent0 (chain f i) (Jet.Return.costs f d i) n+2*n+loss i.
Proof.
 intros H n.
 pose proof (saved_seq _ _ _ _ H (S n) 0).
 unfold spent0, Jet.Return.spent0, value. destruct i; cbn [loss] in *; lia.
Qed.
Lemma every_v f c d : saved f c d 2 -> forall i,
 saved (chain f i) (costs f c i) (Jet.Return.costs f d i) (loss i).
Proof.
 intros H i. induction i;[exact H|]. intros n.
 pose proof (saved_batch f c d i IHi n).
 change (spent0 (chain f i) (costs f c i) n+8*value f i n+6+2*value f i n<=
   Jet.Return.spent0 (chain f i) (Jet.Return.costs f d i) n+8*value f i n+8+2*n+0).
 destruct i;cbn [loss] in *;lia.
Qed.
Lemma every_r f c d g e a : saved f c d 2 -> saved g e e a -> forall i,
 saved (down f g i) (tails f c e i) (Jet.Return.tails f d e i) (a+slack i).
Proof.
 intros H E i. induction i.
 - unfold slack. rewrite Nat.add_0_r. exact E.
 - intros n. specialize (IHi (value f i n)).
   pose proof (saved_batch f c d i (every_v _ _ _ H i) n).
   change (spent0 (chain f i) (costs f c i) n+tails f c e i (value f i n)+2*down f g i (value f i n)<=
           Jet.Return.spent0 (chain f i) (Jet.Return.costs f d i) n+
           Jet.Return.tails f d e i (value f i n)+2*n+(a+2)).
   destruct i;cbn [loss slack] in *;lia.
Qed.
Lemma saved_one : saved add2 c_one Jet.Return.c_one 2.
Proof. intros n. unfold add2,c_one,Jet.Return.c_one. lia. Qed.
Lemma saved_exit : saved add2 r_one r_one 4.
Proof. intros n. unfold add2. lia. Qed.
Lemma saved_odd n : wait_odd n+2*diag n <= Jet.Return.wait_odd n+4+slack n.
Proof.
 pose proof (every_r _ _ _ _ _ _ saved_one saved_exit n 0) as H.
 change (wait_odd n+2*diag n<=Jet.Return.wait_odd n+2*0+(4+slack n)) in H. lia.
Qed.
Lemma saved_zero : saved diag v_zero Jet.Pair.v_zero 2.
Proof.
 intro n. pose proof (saved_odd n).
 unfold v_zero,Jet.Pair.v_zero. destruct n;cbn [slack] in *;lia.
Qed.
Lemma saved_last e : saved idle e e 0.
Proof. intro n. unfold idle;lia. Qed.
Lemma saved_first k :
 first_fee k+2*descend k<=Jet.Pair.first_fee k+2.
Proof.
 pose proof (every_r _ _ _ _ _ _ saved_zero (saved_last one_tail) k 0) as H.
 change (first_fee k+2*descend k<=Jet.Pair.first_fee k+0+(0+slack k)) in H.
 destruct k;cbn [slack] in *;lia.
Qed.
Lemma saved_second k :
 last_fee k+2*descend k<=Jet.Pair.last_fee k+2.
Proof.
 pose proof (every_r _ _ _ _ _ _ saved_zero (saved_last no_tail) k 0) as H.
 change (last_fee k+2*descend k<=Jet.Pair.last_fee k+0+(0+slack k)) in H.
 destruct k;cbn [slack] in *;lia.
Qed.
Lemma same_descent k : Jet.Pair.descend k = descend k.
Proof. reflexivity. Qed.
Local Opaque Jet.Pair.descend descend.
Lemma same_middle : Jet.Pair.middle = middle.
Proof. exact (same_descent 3). Qed.
Local Opaque Jet.Pair.middle middle.
Lemma same_credit : Jet.Pair.credit = credit.
Proof.
 exact (f_equal (fun n => 2*n+5) (eq_trans
     (f_equal (fun n => Jet.Pair.descend (S n)) same_middle)
     (same_descent (S middle)))).
Qed.
Local Opaque first_fee last_fee Jet.Pair.first_fee Jet.Pair.last_fee descend Jnew Jwiki.
Lemma arithmetic a b c d e g m o : a+2*m<=b+2 -> c+2*o<=d+2 -> d=e ->
 g=2*o+5 -> 61+(a+c)+g+2*m<=65+(b+e)+5.
Proof. intros; lia. Qed.
Lemma pad : duration+credit+2*middle<=Jet.Pair.duration+5.
Proof.
 exact (arithmetic (first_fee 3) (Jet.Pair.first_fee 3)
     (last_fee (S middle)) (Jet.Pair.last_fee (S middle))
     (Jet.Pair.last_fee (S Jet.Pair.middle)) credit middle (descend (S middle))
     (saved_first 3) (saved_second (S middle))
     (f_equal (fun n=>Jet.Pair.last_fee (S n)) (eq_sym same_middle)) eq_refl).
Qed.
Local Opaque middle credit duration Jet.Pair.duration Jet.Pair.credit.
Lemma pad_visible : duration+credit+2*Jwiki<=Jet.Pair.duration.
Proof.
 pose proof mid_bound. pose proof roomy. pose proof wiki_lower. pose proof pad. lia.
Qed.
Theorem longer :
 achieves flare duration credit /\
 achieves Jet.Tables.flare Jet.Pair.duration credit /\
 duration+credit+2*Jwiki<=Jet.Pair.duration /\
 duration<Jet.Pair.duration /\
 4*Wtwice (2*Jwiki+1)+9<=credit /\
 (forall t, t<=total 1 -> 4*plus (2*Jwiki) (64+4*t)+9<=credit).
Proof.
 split;[exact blank_run|]. split;[exact (eq_rect _ (achieves Jet.Tables.flare Jet.Pair.duration) Jet.Pair.blank_run _ same_credit)|].
 split;[exact pad_visible|].
 split;[pose proof pad_visible;pose proof gain;lia|].
 split;[exact floor_wiki|exact gap_wiki].
Qed.
Check longer.
Print Assumptions saved_zero.
Print Assumptions pad.
Print Assumptions longer.
