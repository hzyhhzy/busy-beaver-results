From Jump Require Export Results.
From Higher Require Import Upper.

(* Charge a complete descent against its output. The left side leaves
   enough credit for the pending ascents, even at an arbitrary rank. *)
Definition fits c i (g e:nat->nat) :=
 forall n,e n+3*budget i*2^n<=c*2^(g n).
Lemma bridge a i n w u x q v :
 a<=1 -> n+2<=w -> 4*u<=x -> w+1<=x -> i+1<=q ->
 v<=128*q*x ->
  2*n+8*(2*i+a)+10 + v + 3*(128*(2*q))*u <= 3*(128*q)*x.
Proof. intros. nia. Qed.
Lemma descend a i c f p g e :
 a<=1 -> fast 2 f -> bill (budget i) f p -> fits c i g e ->
 fits c (S i) (fun n=>g (Nat.iter (n+2) f 0))
    (fun n=>2*n+8*(2*i+a)+10+spent f p (n+2) 0 + e (Nat.iter (n+2) f 0)).
Proof.
 intros ha hf hp hg n.
 pose proof (block_bill _ _ _ hp (n+2) 0) as H.
 pose proof (iter_fast _ _ (n+2) 0 hf) as h.
 remember (Nat.iter (n+2) f 0) as w.
 eapply Nat.le_trans;[|exact (hg w)].
 unfold budget in *. rewrite Nat.pow_succ_r'.
 assert (p4:4*2^n<=2^w).
 { replace (4*2^n) with (2^(2+n)) by (rewrite Nat.pow_add_r;reflexivity).
   apply Nat.pow_le_mono_r;lia. }
 pose proof (bridge a i n w (2^n) (2^w) (2^i) (spent f p (n+2) 0)
      ha ltac:(lia) p4 (pow_small w) (pow_small i) ltac:(lia)).
 lia.
Qed.
Lemma all_down a c f p g e : a<=1 -> fast 2 f ->
 bill (budget 0) f p -> fits c 0 g e ->
 forall i, fits c i (down f g i) (tails a f p e i).
Proof.
 intros ha hf hp hg i. induction i as [|i IH];[exact hg|].
 exact (descend a i c _ _ _ _ ha (tower_fast f i hf) (all_prices a _ _ ha hf hp i) IH).
Qed.

Lemma odd_down i : fits 128 i (down add2 add2 i) (tails 1 add2 ot r_one i).
Proof.
 apply all_down;[lia|exact odd_base_fast|exact ot_bill|].
 intro n. unfold r_one,add2,budget.
 rewrite Nat.pow_add_r. change (2^0) with 1. change (2^2) with 4.
 pose proof (pow_small n). lia.
Qed.
Lemma diag_bill : bill (budget 0) Steps.diag fee0.
Proof.
 intro n. pose proof (odd_down (S n) 0) as h.
 unfold fee0,Steps.diag,budget in *.
 rewrite Nat.pow_succ_r' in h. change (2^0) with 1 in *.
 pose proof (pow_small n). lia.
Qed.
Lemma even_down i : fits 384 i (down Steps.diag idle i)
                                     (tails 0 Steps.diag fee0 (fun _=>0) i).
Proof.
 apply all_down;[lia|exact strong|exact diag_bill|].
 intro n. unfold idle,budget. change (2^0) with 1. lia.
Qed.
Lemma inside i : inner_time i+3*budget i <=384*2^(descent i).
Proof.
 pose proof (even_down i 0) as h. change (2^0) with 1 in h.
 unfold inner_time,descent. lia.
Qed.
Lemma cycle_bill : bill 384 turn Shuttle.Tables.price.
Proof.
 intro n. pose proof (inside (n+3)) as h.
 unfold Shuttle.Tables.price,turn,budget in *.
 rewrite Nat.pow_add_r in h. change (2^3) with 8 in h.
 pose proof (pow_small n). lia.
Qed.
Print Assumptions diag_bill.
Print Assumptions inside.
Print Assumptions cycle_bill.
