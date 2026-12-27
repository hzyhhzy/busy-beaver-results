From Higher Require Import Core.
From Braid Require Export Return.

Lemma scan k l z : runs body (2*k) (CR l G (zeros (2*k) z)) (CR (ones (2*k) l) G z).
Proof.
 revert l. induction k;intro l;[reflexivity|].
 replace (2*S k) with (S(S(2*k))) by lia.
 assert (a:runs body 2 (CR l G (zeros (S(S(2*k))) z))
                           (CR (c1(c1 l)) G (zeros (2*k) z))).
 { cbn [zeros]. destruct (zeros (2*k) z);reflexivity. }
 via a. cbn [ones]. rewrite <- !c1_comm. last (IHk _). all:lia.
Qed.
Lemma gate_v n z : runs body (4*n+8) (X 0 n (V z)) (X (S (2*n)) 0 (R z)).
Proof.
 via (after_v _ _ _).
 assert (a:runs body (2*S n) (CL nil G (zeros (2*n+1) (c1 (c1 z))))
                              (CR (ones (2*S n) nil) G (c1 (c1 z)))).
 { pose proof (scan (S n) nil (c1(c1 z))) as h.
   replace (2*S n) with (S (2*n+1)) in * by lia. cbn [zeros] in h. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a. replace (2*S n) with (S(S(2*n))) by lia.
 assert (e:runs body 2 (CR (ones (S(S(2*n))) nil) G (c1 (c1 z)))
                      (X (S(2*n)) 0 (R z))) by reflexivity.
 last e. all:lia.
Qed.
Definition gate n z := CR (ones 3 (ones (2*n) nil)) I (c1 z).
Lemma gate_r n z : runs body (4*n+7) (X 0 n (R z)) (gate n z).
Proof.
 via (after_r _ _ _).
 assert (a:runs body (2*S n) (CL nil G (zeros (2*n+2) (c1 z)))
                              (CR (ones (2*S n) nil) G (R z))).
 { pose proof (scan (S n) nil (R z)) as h.
   unfold R in h. rewrite c0_comm in h. replace (2*S n) with (2*n+2) in * by lia. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a. replace (2*S n) with (S(S(2*n))) by lia.
 assert (e:runs body 1 (CR (ones (S(S(2*n))) nil) G (R z))
                      (gate n z)) by reflexivity.
 last e. all:lia.
Qed.

Print Assumptions gate_v.
Print Assumptions gate_r.

Definition mark n w := X (2*(n+2)) 0 (R w).
Definition stop n := CR (ones 4 (c0 (ones 3 (ones (2*n) nil)))) Z (R nil).
Definition residual z := R (c0 z).
Lemma cut k z : runs body k (CL (ones k nil) L z) (CL nil L (zeros k z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 assert (q:runs body 1 (CL (ones (S k) nil) L z) (CL (ones k nil) L (c0 z))) by reflexivity.
 via q. cbn [zeros]. rewrite <-c0_comm. last (IHk _). all:lia.
Qed.
Lemma load n z : runs body (6*n+14) (X 0 n (R (U z)))
                          (X 0 0 (R (zeros (2*n+3) (U (c0 z))))).
Proof.
 via (gate_r n (U z)).
 assert (a:runs body 3 (gate n (U z)) (CL (ones 3 (ones (2*n) nil)) L (U (c0 z))))
    by reflexivity.
 via a. rewrite ones_cat. via (cut (3+2*n) (U (c0 z))).
 replace (2*n+3) with (3+2*n) by lia.
 assert (b:forall w,runs body 1 (CL nil L w) (X 0 0 (R w))) by (intro w;reflexivity).
 last (b _). all:lia.
Qed.
Lemma more n z : runs body (4*n+21) (X 0 n (R (zeros 3 z))) (mark n z).
Proof.
 via (gate_r n _).
 assert (h:runs body 14 (gate n (zeros 3 z)) (mark n z)).
 { unfold mark. replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia. destruct z;reflexivity. }
 last h. all:lia.
Qed.
Lemma end1 n : runs body (4*n+29) (X 0 n (R (residual nil))) (mark n (ones 2 nil)).
Proof.
 via (gate_r n _).
 assert (h:runs body 22 (gate n (residual nil)) (mark n (ones 2 nil))).
 { unfold mark. replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia. reflexivity. }
 last h. all:lia.
Qed.
Lemma end2 n : runs body (4*n+37) (X 0 n (R (residual (U nil)))) (mark n (ones 4 nil)).
Proof.
 via (gate_r n _).
 assert (h:runs body 30 (gate n (residual (U nil))) (mark n (ones 4 nil))).
 { unfold mark. replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia. reflexivity. }
 last h. all:lia.
Qed.
Lemma end3 n : runs body (4*n+14)
  (X 0 n (R (residual (ones 3 nil)))) (stop n).
Proof.
 via (gate_r n _).
 assert (h:runs body 7 (gate n (residual (ones 3 nil))) (stop n)) by reflexivity.
 last h. all:lia.
Qed.
Lemma score_of n : score (stop n)=2*n+8.
Proof.
 unfold stop. rewrite scoreR,count_ones,count0,!count_ones. cbn [count R c0]. lia.
Qed.
Print Assumptions load.
Print Assumptions more.
Print Assumptions end3.
