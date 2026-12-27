From Weave Require Export Paths.

(* Blank pair after the marker. The last two cells on the left
   will not contribute to the rank of the new call. *)
Lemma copy_left k z :
 runs body (k+7) (gate (S(S k)) (V z)) (X 0 0 (ones k (V (R z)))).
Proof.
 assert (a:runs body 5 (gate (S(S k)) (V z))
                  (CL (ones (S k) nil) H (V (R z)))) by (destruct z;reflexivity).
 via a. last (preserve (S k) (V (R z))). all:lia.
Qed.
Lemma call_gate n z :
 runs body (20*n+54) (X 0 n (R (V z))) (X (2*(n+2)) 0 (V (R z))).
Proof.
 via (fork n (V z)).
 replace (2*n+6) with (S(S(2*(n+2)))) by lia.
 via (copy_left _ z). last (incs0 (2*(n+2)) 0 (V (R z))). all:unfold ut;lia.
Qed.
Lemma cycle n z : runs body (fee n) (X 0 n (R (V z))) (X 0 (turn n) (R z)).
Proof. exact (cat (call_gate n z) (arrive (n+2) z)). Qed.
Lemma cycles k n z : runs body (spent turn fee k n)
  (X 0 n (R (vs k z))) (X 0 (Nat.iter k turn n) (R z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 rewrite vs_more. exact (cat (IHk (V z)) (cycle _ z)).
Qed.

(* A second marker after the first converts the left ones into
   zeros to the right. The final unpaired zero precedes the next marker. *)
Lemma peel k z : runs body 5 (gate (S k) (R z)) (gate k (R (c0 z))).
Proof. destruct k;reflexivity. Qed.
Lemma wipe k z : runs body (5*k) (gate k (R z)) (gate 0 (R (zeros k z))).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 via (peel k z). cbn [zeros]. rewrite <-c0_comm. last (IHk _). all:lia.
Qed.
Lemma empty z : runs body 7 (gate 0 (R z)) (gate 2 (c0 z)).
Proof. destruct z;reflexivity. Qed.
Lemma shift k z :
 runs body (5*S k+14) (gate (S k) (R z)) (X 0 0 (V (R (zeros k z)))).
Proof.
 via (wipe _ z). via (empty _). last (copy_left 0 (zeros k z)). all:lia.
Qed.
Lemma reload n z :
 runs body (14*n+59) (X 0 n (R (R z))) (X 0 0 (V (R (vs (n+2) (c0 z))))).
Proof.
 via (fork n (R z)).
 replace (2*n+6) with (S (S (2*(n+2)))) by lia.
 unfold vs. rewrite c0_comm. last (shift (S (2*(n+2))) z). all:lia.
Qed.
Lemma seven z : runs body (base_fee 0) (X 0 0 (V z)) (X 0 7 z).
Proof. exact (call_zero 0 z). Qed.
Lemma again n z : runs body (price n) (X 0 n (R (R z))) (X 0 (batch n) (R (c0 z))).
Proof. exact (cat (cat (reload n z) (seven _)) (cycles (n+2) 7 (c0 z))). Qed.

(* A leading one at the gate. K, M and N retain three
   ones on the leftward sweep. N reads a blank exactly at residue 2. *)
Definition stop n := CR (c1 nil) Z (c0 (ones (2*n+6) (R nil))).
Lemma sweep j z : runs body (3*j) (CR (ones (3*j) nil) K (U z))
                          (CR nil K (ones (S (3*j)) z)).
Proof.
 revert z. induction j;intro z;[reflexivity|].
 replace (3*S j) with (S(S(S(3*j)))) by lia.
 assert (a:runs body 3 (CR (ones (S(S(S(3*j)))) nil) K (U z))
                        (CR (ones (3*j) nil) K (U (ones 3 z)))) by reflexivity.
 via a. pose proof (IHj (ones 3 z)) as h.
 rewrite ones_cat in h. replace (S (3*j)+3) with (S(S(S(S(3*j))))) in h by lia.
 last h. all:lia.
Qed.
Lemma terminal j z :
 runs body (3*j+6) (gate (3*j+2) (U z))
      (CR (c1 nil) Z (c0 (ones (3*j+2) (R z)))).
Proof.
 replace (3*j+2) with (S(S(3*j))) by lia.
 assert (a:runs body 3 (gate (S(S(3*j))) (U z))
              (CR (ones (3*j) nil) K (U (U (R z))))) by reflexivity.
 via a. via (sweep j (U (R z))).
 unfold U. rewrite c1_comm.
 assert (b:runs body 3 (CR nil K (c1 (ones (S (3*j)) (R z))))
              (CR (c1 nil) Z (c0 (ones (S(S(3*j))) (R z))))) by reflexivity.
 last b. all:lia.
Qed.
Lemma finish n : (exists k,n=6*k+1) ->
 runs body (6*n+25) (X 0 n (R (U nil))) (stop n).
Proof.
 intros [k e]. via (fork n (U nil)).
 unfold stop. replace (2*n+6) with (3*(4*k+2)+2) by lia.
 last (terminal (4*k+2) nil). all:lia.
Qed.
Print Assumptions cycle.
Print Assumptions again.
Print Assumptions finish.
