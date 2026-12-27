From Twelve Require Export Compare.
From Coil Require Export Paths.

Lemma backscan k r : runs body k (CL (ones k nil) Mm r)
                                  (CL nil Mm (ones k r)).
Proof.
 revert r. induction k;intro r;[reflexivity|].
 assert (e:runs body 1 (CL (ones (S k) nil) Mm r) (CL (ones k nil) Mm (c1 r)))
  by reflexivity.
 via e. cbn [ones]. rewrite <- c1_comm. last (IHk _).
Qed.

Lemma rewind k z :
 runs body (S(S k)+5) (gate (S(S k)) (c0 z)) (gate 3 (ones k (R z))).
Proof.
 assert (a:runs body 2 (gate (S(S k)) (c0 z))
                       (CL (ones (S k) nil) Mm (R z))) by (destruct z;reflexivity).
 via a. via (backscan (S k) (R z)).
 assert (b:runs body 4 (CL nil Mm (ones (S k) (R z))) (gate 3 (ones k (R z)))).
 { cbn [ones]. destruct (ones k (R z));reflexivity. }
 exact b. change (S k+4=k+5). lia.
Qed.
Lemma load k z : runs body (k+54) (gate (k+6) (c0 z))
                                  (X 4 0 (R (ones k (R z)))).
Proof.
 replace (k+6) with (S(S(4+k))) by lia.
 via (rewind (4+k) z). rewrite <-ones_cat.
 last (four 3 (ones k (R z))). all:lia.
Qed.
Lemma erase k z : runs body 8 (gate (S k) (U (U (R z))))
                                (gate (S k) (c0(c0(R z)))).
Proof. destruct z;reflexivity. Qed.
Lemma advance k z : runs body 9 (gate k (ones 3 (R z))) (gate (k+5) z).
Proof.
 replace (k+5) with (S(S(S(S(S k))))) by lia.
 destruct k,z;reflexivity.
Qed.
Definition t1:=U (U (R nil)).
Definition a1:=R (c0 (R nil)).
Definition t2:=ones 3 a1.
Definition t3:=R (R nil).
Definition a3:=R (U (R nil)).
Definition t4:=ones 3 a3.
Lemma gate_one n : runs body (6*n+78) (X 0 n (R t1))
                    (X 4 0 (R (ones (2*n+1) a1))).
Proof.
 via (fork n t1). replace (2*n+7) with (S(2*n+6)) by lia.
 via (erase (2*n+6) nil). replace (S(2*n+6)) with (2*n+1+6) by lia.
 last (load (2*n+1) (c0 (R nil))). all:lia.
Qed.
Lemma gate_two n : runs body (6*n+84) (X 0 n (R t2))
                    (X 4 0 (R (ones (2*n+6) t3))).
Proof.
 via (fork n t2). via (advance (2*n+7) (c0 (R nil))).
 replace (2*n+7+5) with (2*n+6+6) by lia.
 last (load (2*n+6) (R nil)). all:lia.
Qed.
Lemma gate_three n : runs body (6*n+70) (X 0 n (R t3))
                       (X 4 0 (R (ones (2*n+1) a3))).
Proof.
 via (fork n t3). replace (2*n+7) with (2*n+1+6) by lia.
 last (load (2*n+1) (U (R nil))). all:lia.
Qed.
Definition stop n := CR (c1(c0(ones (2*n+12) nil))) Z (U nil).
Lemma gate_end n : runs body (4*n+26) (X 0 n (R t4)) (stop n).
Proof.
 via (fork n t4). via (advance (2*n+7) (U (R nil))).
 replace (2*n+7+5) with (2*n+12) by lia.
 assert (h:runs body 2 (gate (2*n+12) (U (R nil))) (stop n)) by reflexivity.
 last h. all:lia.
Qed.
Print Assumptions load.
Print Assumptions gate_one.
Print Assumptions gate_two.
Print Assumptions gate_three.
Print Assumptions gate_end.
