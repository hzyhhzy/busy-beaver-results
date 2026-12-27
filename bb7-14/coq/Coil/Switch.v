From Coil Require Export Motion.

Definition gate k z:=CR (ones k nil) K z.
Lemma gj l z : runs body 2 (CR l J (V z)) (CR (c1(c1 l)) J z).
Proof. destruct z;reflexivity. Qed.
Lemma start_scan z : runs body 2 (CR nil G (c0 z)) (CR (c1 nil) J (c0 z)).
Proof. destruct z;reflexivity. Qed.
Lemma count_pairs k l z :
    runs body (2*k) (CR l J (vs k z)) (CR (ones (2*k) l) J z).
Proof.
 unfold vs. revert l. induction k; intro l;[reflexivity|].
 replace (2*S k) with (S(S(2*k))) by lia.
 via (gj l (zeros (2*k) z)). cbn [ones]. rewrite <- !c1_comm. last (IHk _). all:lia.
Qed.
Lemma to_j b n z : runs body (4*n+13) (X 0 n (command b z))
                         (CR (ones (2*n+5) nil) J (trailer b z)).
Proof.
 via (bottom b n z). assert (s:runs body 2 (CR nil G (vs (n+2) (trailer b z)))
                         (CR (c1 nil) J (vs (n+2) (trailer b z)))).
 { unfold vs. replace (2*(n+2)) with (S(2*n+3)) by lia. apply start_scan. }
 via s.
 pose proof (count_pairs (n+2) (c1 nil) (trailer b z)) as p.
 rewrite c1_comm in p. replace (2*n+5) with (S (2*(n+2))) by lia.
 last p. all:lia.
Qed.
Lemma retreat k z : runs body (k+3) (CR (ones (S k) nil) J (U z))
                                 (CR (c1 nil) A (ones k (R z))).
Proof.
 assert (h:runs body 2 (CR (ones (S k) nil) J (U z))
                       (CL (ones k nil) H (R z))) by reflexivity.
 via h. last (preserve k _). all:lia.
Qed.
Lemma gate_v n z : runs body (20*n+41) (X 0 n (V z))
                                   (X (2*S n+1) 0 (R (U z))).
Proof.
 via (to_j false n z).
 replace (2*n+5) with (S(2*n+4)) by lia.
 via (retreat (2*n+4) (U z)).
 replace (2*n+4) with (S(2*n+3)) by lia.
 replace (2*S n+1) with (2*n+3) by lia.
 last (incs0 (2*n+3) 0 (R (U z))). all:unfold ut;lia.
Qed.
Lemma fork n z : runs body (4*n+15) (X 0 n (R z)) (gate (2*n+7) z).
Proof.
 via (to_j true n z).
 replace (2*n+7) with (S(S(2*n+5))) by lia.
 assert (e:runs body 2 (CR (ones (2*n+5) nil) J (trailer true z))
                        (gate (S(S(2*n+5))) z)).
 { destruct z;reflexivity. }
 last e. all:lia.
Qed.
Lemma four k z : runs body (8*k+19) (gate k (ones 4 z)) (X (k+1) 0 (R z)).
Proof.
 assert (a:runs body 7 (gate k (ones 4 z))
                         (CR (ones (S(S(S k))) nil) J (U z))) by (destruct k;reflexivity).
 via a. via (retreat (S(S k)) z).
 replace (k+1) with (S k) by lia.
 last (incs0 (S k) 0 (R z)). all:unfold ut;lia.
Qed.
Lemma drop4 n z : runs body (20*n+90) (X 0 n (R (ones 4 z)))
                      (X (2*(n+4)) 0 (R z)).
Proof.
 via (fork n (ones 4 z)). replace (2*(n+4)) with (2*n+7+1) by lia.
 last (four _ z). all:lia.
Qed.
Print Assumptions gate_v.
Print Assumptions fork.
Print Assumptions drop4.
