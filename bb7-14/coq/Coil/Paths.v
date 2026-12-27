From Coil Require Export Switch.

(* Each recursive call first rebuilds the prefix as j unary raises.
   The final 11 restores two levels for 00. For 01 the next action
   is another 01, at the lower level and on the updated argument. *)
Lemma descend_once b j f p : call body j f p -> forall n z,
   runs body (2*n + 8*j + 10 + spent f p (n+2) 0)
       (X (S (S j)) n (command b z))
       (X j (Nat.iter (n+2) f 0) (trailer b z)).
Proof.
  intros small n z. via (more b j n z).
  via (incs0 j 0 (vs (n+2) (trailer b z))).
  last (calls body j f p small (n+2) 0 (trailer b z)).
  all:unfold ut; lia.
Qed.
Lemma call_up j f p : call body j f p ->
  call body (S(S j)) (fun n=>Nat.iter (n+2) f 0) (upcost j f p).
Proof.
  intros small n z.
  via (descend_once false j f p small n z).
  last (incs 2 j (Nat.iter (n+2) f 0) z).
  all:unfold upcost,ut;lia.
Qed.
Lemma run_v b f p : call body b f p ->
     forall k, call body (2*k+b) (tower f k) (prices f p b k).
Proof.
  intros small k. induction k as [|k IH]; [exact small|].
  replace (2*S k+b) with (S(S(2*k+b))) by lia.
  exact (call_up _ _ _ IH).
Qed.

Lemma run_r b f p g e z goal :
  call body b f p ->
  (forall n,runs body (e n) (X b n (R z)) (goal (g n))) ->
  forall i n,runs body (tails b f p e i n)
                       (X (2*i+b) n (R z)) (goal (down f g i n)).
Proof.
  intros small last0 i. induction i as [|i IH]; [exact last0|].
  intro n. replace (2*S i+b) with (S(S(2*i+b))) by lia.
  via (descend_once true _ _ _ (run_v b f p small i) n z).
  last (IH (tower f (S i) n)). all:reflexivity.
Qed.
Lemma call_zero : call body 0 diag3 base_fee.
Proof.
  intros n z.
  exact (cat (gate_v n z)
       (run_r 1 add2 ot add3 one_fee (U z) (fun k=>X 0 k z)
              one_v (fun x=>one_r x z) (S n) 0)).
Qed.

Lemma arrive k z : runs body (scan k) (X (2*k) 0 (R z))
                             (X 0 (descend k) (R z)).
Proof.
 rewrite <- (Nat.add_0_r (2*k)).
 exact (run_r 0 diag3 base_fee idle (fun _=>0) z (fun n=>X 0 n (R z))
         call_zero (fun n=>eq_refl) k 0).
Qed.
Lemma cycle n z : runs body (fee n) (X 0 n (R (ones 4 z)))
                                       (X 0 (phase n) (R z)).
Proof. exact (cat (drop4 n z) (arrive (n+4) z)). Qed.
Lemma cycles k n z : runs body (spent phase fee k n)
  (X 0 n (R (ones (4*k) z))) (X 0 (Nat.iter k phase n) (R z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 replace (4*S k) with (4*k+4) by lia.
 rewrite <-ones_cat. exact (cat (IHk (ones 4 z)) (cycle _ z)).
Qed.
Print Assumptions call_zero.
Print Assumptions arrive.
Print Assumptions cycles.
