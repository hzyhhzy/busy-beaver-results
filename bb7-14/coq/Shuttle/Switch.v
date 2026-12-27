From Shuttle Require Export Motion.

Lemma gj l z : runs body 2 (CR l G (V z)) (CR (c1(c1 l)) G z).
Proof. destruct z;reflexivity. Qed.
Lemma count_pairs k l z :
    runs body (2*k) (CR l G (vs k z)) (CR (ones (2*k) l) G z).
Proof.
  unfold vs. revert l. induction k; intro l; [reflexivity|].
  replace (2*S k) with (S(S(2*k))) by lia.
  via (gj l (zeros (2*k) z)).
  cbn [ones]. rewrite <- !c1_comm. last (IHk _). all:lia.
Qed.
Lemma odd_out k z : runs body (k+3) (CR (ones (S k) nil) G (c1(c1 z)))
                                 (CR (c1 nil) A (ones (S k) (R z))).
Proof.
  assert (g:runs body 2 (CR (ones (S k) nil) G (c1(c1 z)))
                   (CL (ones k nil) I (c1 (R z)))) by reflexivity.
  via g. cbn [ones]. rewrite <- c1_comm. last (preserve k _). all:lia.
Qed.
Lemma gate_v n z : runs body (20*n+38) (X 0 n (V z))
                                   (X (2*S n+1) 0 (R z)).
Proof.
  via (bottom false n z).
  via (count_pairs (n+2) nil _).
  replace (2*(n+2)) with (S(2*n+3)) by lia.
  via (odd_out (2*n+3) z).
  replace (2*S n+1) with (2*n+3) by lia.
  last (incs0 (2*n+3) 0 (R z)). all:unfold ut;lia.
Qed.

Lemma fork n z : runs body (4*n+13) (X 0 n (R z))
                       (CR (ones (2*n+6) nil) K z).
Proof.
 via (bottom true n z).
 via (count_pairs (n+2) nil _).
 replace (2*n+6) with (S(S(2*(n+2)))) by lia.
 assert (e: runs body 2 (CR (ones (2*(n+2)) nil) G (R z))
                         (CR (ones (S(S(2*(n+2)))) nil) K z)).
 { destruct z;reflexivity. }
 last e. all:lia.
Qed.
Lemma trip k z : runs body (k+6)
    (CR (ones k nil) K (U (U (U z))))
    (CR (c1 nil) A (ones (S k) (R z))).
Proof.
 assert (e:runs body 5 (CR (ones k nil) K (U (U (U z))))
                          (CL (ones k nil) I (c1 (R z)))) by reflexivity.
 via e. cbn [ones]. rewrite <- c1_comm. last (preserve k _). all:lia.
Qed.
Lemma drop3 n z : runs body (20*n+67) (X 0 n (R (U (U (U z)))))
                      (X (2*(n+3)) 0 (R z)).
Proof.
 via (fork n (U (U (U z)))). via (trip _ z).
 replace (2*(n+3)) with (2*n+6) by lia.
 last (incs0 (2*n+6) 0 (R z)). all:unfold ut;lia.
Qed.
Lemma backscan k r : runs body k (CL (ones k nil) Mm r)
                                  (CL nil Mm (ones k r)).
Proof.
 revert r. induction k;intro r;[reflexivity|].
 assert (e:runs body 1 (CL (ones (S k) nil) Mm r) (CL (ones k nil) Mm (c1 r)))
  by reflexivity.
 via e. cbn [ones]. rewrite <- c1_comm. last (IHk _).
Qed.
Print Assumptions gate_v.
Print Assumptions fork.
Print Assumptions drop3.
