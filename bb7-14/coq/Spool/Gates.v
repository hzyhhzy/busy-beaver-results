From Twelve Require Export Compare.
From Spool Require Export Paths.

(* K reads a zero. M sweeps back, then B and E seed the four
   promotions. The untouched suffix starts exactly two cells into
   the original run of ones. *)
Lemma direct k :
 runs body (k+50) (CR (ones (S(S k)) nil) K nil)
                   (X 4 0 (R (ones k nil))).
Proof.
 assert (a:runs body 1 (CR (ones (S(S k)) nil) K nil)
                       (CL (ones (S(S k)) nil) Mm (c1 nil))) by reflexivity.
 via a. via (backscan (S(S k)) (c1 nil)). rewrite c1_comm.
 assert (b:runs body 19 (CL nil Mm (c1 (ones (S(S k)) nil)))
                       (X 0 0 (ones 4 (R (ones k nil))))) by reflexivity.
 via b. last (Spool.Motion.incs0 4 0 (R (ones k nil))). all:unfold ut;lia.
Qed.
Lemma first n : runs body (6*n+67) (X 0 n (R nil))
                                (X 4 0 (R (ones (2*n+4) nil))).
Proof.
 via (fork n nil). replace (2*n+6) with (S(S(2*n+4))) by lia.
 last (direct (2*n+4)). all:lia.
Qed.

(* When one 1 is left, K and L turn around. F erases the whole
   string. After the pair scanner, K sees the same empty suffix,
   with four more cells to its left than in the direct case. *)
Lemma bounce n : runs body (4*n+20) (CR (ones (2*n+6) nil) K (U nil))
                              (CR (ones (2*n+10) nil) K nil).
Proof.
 assert (a:runs body 2 (CR (ones (2*n+6) nil) K (U nil))
                        (CL (ones (S(2*n+6)) nil) F (c1 nil))) by reflexivity.
 via a. via (fscan (S(2*n+6)) nil (c1 nil)).
 via (fstop nil (zeros (S(2*n+6)) (c1 nil))).
 assert (b:runs body 0 (CL nil G (c0 (zeros (S(2*n+6)) (c1 nil))))
                        (CR nil G (vs (n+4) (R nil)))).
 { unfold vs. change (runs body 0 (CL nil G (c0 (zeros (S(2*n+6)) (c1 nil))))
                 (CR nil G (zeros (2*(n+4)) (c0 (c1 nil))))).
   rewrite c0_comm.
   replace (2*(n+4)) with (S(S(2*n+6))) by lia.
   cbn [zeros]. destruct (zeros (2*n+6) (c1 nil));reflexivity. }
 via b.
 via (count_pairs (n+4) nil (R nil)).
 replace (2*n+10) with (S(S(2*(n+4)))) by lia.
 assert (e:runs body 2 (CR (ones (2*(n+4)) nil) G (R nil))
                        (CR (ones (S(S(2*(n+4)))) nil) K nil)) by reflexivity.
 last e. all:lia.
Qed.
Lemma second n : runs body (10*n+91) (X 0 n (R (U nil)))
                                (X 4 0 (R (ones (2*n+8) nil))).
Proof.
 via (fork n (U nil)). via (bounce n).
 replace (2*n+10) with (S(S(2*n+8))) by lia.
 last (direct (2*n+8)). all:lia.
Qed.
Definition stop n := CR (ones (2*n+9) nil) Z nil.
Lemma end_here n : runs body (4*n+16) (X 0 n (R (U (U nil)))) (stop n).
Proof.
 via (fork n (U (U nil))).
 unfold stop. replace (2*n+9) with (S(S(S(2*n+6)))) by lia.
 assert (e:runs body 3 (CR (ones (2*n+6) nil) K (U (U nil)))
                        (CR (ones (S(S(S(2*n+6)))) nil) Z nil)) by reflexivity.
 last e. all:lia.
Qed.
Print Assumptions first.
Print Assumptions bounce.
Print Assumptions second.
