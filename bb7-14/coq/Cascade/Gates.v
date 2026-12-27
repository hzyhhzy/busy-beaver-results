From Cascade Require Export Paths.

(* One pair after the marker. The last two cells on the left
   will not contribute to the rank of the new call. *)
Lemma copy_left k z :
 runs body (k+7) (gate (S(S k)) (ones 2 z)) (X 0 0 (ones k (V (R z)))).
Proof.
 assert (a:runs body 5 (gate (S(S k)) (ones 2 z))
                  (CL (ones (S k) nil) H (V (R z)))) by (destruct z;reflexivity).
 via a. last (preserve (S k) (V (R z))). all:lia.
Qed.
Lemma call_gate n z :
 runs body (20*n+54) (X 0 n (R (ones 2 z))) (X (2*(n+2)) 0 (V (R z))).
Proof.
 via (fork n (ones 2 z)).
 replace (2*n+6) with (S(S(2*(n+2)))) by lia.
 via (copy_left _ z). last (incs0 (2*(n+2)) 0 (V (R z))). all:unfold ut;lia.
Qed.
Lemma cycle n z : runs body (fee n) (X 0 n (R (ones 2 z))) (X 0 (turn n) (R z)).
Proof. exact (cat (call_gate n z) (arrive (n+2) z)). Qed.
Lemma cycles k n z : runs body (spent turn fee k n)
  (X 0 n (R (ones (2*k) z))) (X 0 (Nat.iter k turn n) (R z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 replace (2*S k) with (2*k+2) by lia. rewrite <-ones_cat. exact (cat (IHk (ones 2 z)) (cycle _ z)).
Qed.


Lemma peel k z : runs body 3 (gate (S k) (c0 z)) (gate k (c0 (U z))).
Proof. destruct k,z;reflexivity. Qed.
Lemma wipe k z : runs body (3*k) (gate k (c0 z)) (gate 0 (c0 (ones k z))).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 via (peel k z). cbn [ones]. rewrite <-c1_comm. last (IHk _). all:lia.
Qed.
Lemma empty z : runs body 5 (gate 0 (c0 z)) (gate 2 z).
Proof. destruct z;reflexivity. Qed.
Lemma return_left k z :
 runs body (3*S(S k)+12) (gate (S(S k)) (c0 z)) (X 0 0 (V (R (ones k z)))).
Proof.
 via (wipe _ z). via (empty _). last (copy_left 0 (ones k z)). all:lia.
Qed.
Lemma reload n z : runs body (10*n+45) (X 0 n (R (c0 z)))
                                      (X 0 0 (V (R (ones (2*(n+2)) z)))).
Proof.
 via (fork n (c0 z)).
 replace (2*n+6) with (S(S (2*(n+2)))) by lia.
 last (return_left (2*(n+2)) z). all:lia.
Qed.
Lemma seven z : runs body (base_fee 0) (X 0 0 (V z)) (X 0 7 z).
Proof. exact (call_zero 0 z). Qed.
Lemma again n z : runs body (batch_price n) (X 0 n (R (c0 z))) (X 0 (batch n) (R z)).
Proof. exact (cat (cat (reload n z) (seven _)) (cycles (n+2) 7 z)). Qed.
Lemma batches k n z :
 runs body (spent batch batch_price k n) (X 0 n (R (zeros k z)))
                            (X 0 (Nat.iter k batch n) (R z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 cbn [zeros]. rewrite <-c0_comm. exact (cat (IHk _) (again _ z)).
Qed.

(* The 100 branch starts the second loop. The 101 branch halts. *)
Definition last_word := U (R nil).
Lemma scan k r : runs body k (CL (ones k nil) Nn r) (CL nil Nn (zeros k r)).
Proof.
 revert r. induction k;intro r;[reflexivity|].
 assert (a:runs body 1 (CL (ones (S k) nil) Nn r)
                       (CL (ones k nil) Nn (c0 r))) by reflexivity.
 via a. cbn [zeros]. rewrite <-c0_comm. last (IHk _). all:lia.
Qed.
Lemma back k :
 runs body (S k+11) (gate (S k) (U nil))
                  (gate 0 (zeros (S k+3) last_word)).
Proof.
 assert (a:runs body 9 (gate (S k) (U nil))
         (CL (ones (S(S k)) nil) Nn last_word)) by reflexivity.
 via a. via (scan _ last_word).
 replace (S k+3) with (S(S(S(S k)))) by lia.
 assert (d:runs body 1 (CL nil Nn (zeros (S(S k)) last_word))
                        (gate 0 (zeros (S(S(S(S k)))) last_word))).
 { change (runs body 1 (CL nil Nn (zeros (S(S k)) last_word))
            (gate 0 (V (zeros (S(S k)) last_word)))).
   destruct (zeros (S(S k)) last_word);reflexivity. }
 last d. all:lia.
Qed.
Lemma generate n :
 runs body (6*n+55) (X 0 n (R (U nil))) (X 0 0 (V (R (zeros (2*n+7) last_word)))).
Proof.
 via (fork n (U nil)).
 replace (2*n+6) with (S(2*n+5)) by lia.
 via (back (2*n+5)).
 replace (S (2*n+5)+3) with (S(S(2*n+7))) by lia.
 via (empty (c0 (zeros (2*n+7) last_word))).
 last (return_left 0 (zeros (2*n+7) last_word)). all:lia.
Qed.
Definition stop n := CR (ones 3 (c0 (ones (2*n+6) nil))) Z nil.
Lemma finish n : runs body (4*n+18) (X 0 n (R last_word)) (stop n).
Proof.
 via (fork n last_word).
 assert (a:runs body 3 (gate (2*n+6) last_word) (stop n)) by reflexivity.
 last a. all:lia.
Qed.
Print Assumptions cycle.
Print Assumptions again.
Print Assumptions batches.
Print Assumptions generate.
Print Assumptions finish.
