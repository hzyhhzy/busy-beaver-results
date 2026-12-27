From Higher Require Import Core.
From Thread Require Export Return.

Lemma scan k l z : runs body (2*k) (CR l I (zeros (2*k) z)) (CR (ones (2*k) l) I z).
Proof.
 revert l. induction k;intro l;[reflexivity|].
 replace (2*S k) with (S(S(2*k))) by lia.
 assert (a:runs body 2 (CR l I (zeros (S(S(2*k))) z))
                           (CR (c1(c1 l)) I (zeros (2*k) z))).
 { cbn [zeros]. destruct (zeros (2*k) z);reflexivity. }
 via a. cbn [ones]. rewrite <- !c1_comm. last (IHk _). all:lia.
Qed.
Lemma gate_v n z : even n -> runs body (4*n+8) (X 0 n (V z)) (X (S (2*n)) 0 (R z)).
Proof.
 intro he. via (after_v _ _ _ he).
 assert (a:runs body (2*S n) (CL nil I (zeros (2*n+1) (c1 (c1 z))))
                              (CR (ones (2*S n) nil) I (c1 (c1 z)))).
 { pose proof (scan (S n) nil (c1(c1 z))) as h.
   replace (2*S n) with (S (2*n+1)) in * by lia. cbn [zeros] in h. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a. replace (2*S n) with (S(S(2*n))) by lia.
 assert (e:runs body 2 (CR (ones (S(S(2*n))) nil) I (c1 (c1 z)))
                      (X (S(2*n)) 0 (R z))) by reflexivity.
 last e. all:lia.
Qed.
Definition gate n z := CR (ones 3 (ones (2*n) nil)) K (c1 z).
Lemma gate_r n z : even n -> runs body (4*n+7) (X 0 n (R z)) (gate n z).
Proof.
 intro he. via (after_r _ _ _ he).
 assert (a:runs body (2*S n) (CL nil I (zeros (2*n+2) (c1 z)))
                              (CR (ones (2*S n) nil) I (R z))).
 { pose proof (scan (S n) nil (R z)) as h.
   unfold R in h. rewrite c0_comm in h. replace (2*S n) with (2*n+2) in * by lia. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a. replace (2*S n) with (S(S(2*n))) by lia.
 assert (e:runs body 1 (CR (ones (S(S(2*n))) nil) I (R z))
                      (gate n z)) by reflexivity.
 last e. all:lia.
Qed.

Definition stop n:=CR (ones 5 (ones (2*n) nil)) Z nil.
Definition mark n w:=X (2*S n) 0 (R w).
Lemma more n z : even n -> runs body (4*n+11) (X 0 n (R (c0 z))) (mark n z).
Proof.
 intro h. via (gate_r n (c0 z) h).
 assert (e:runs body 4 (gate n (c0 z)) (mark n z)).
 { unfold mark. replace (2*S n) with (S(S(2*n))) by lia. destruct z; reflexivity. }
 last e. all:lia.
Qed.
Lemma finish n : even n -> runs body (4*n+9) (X 0 n (R (U nil))) (stop n).
Proof.
 intro h. via (gate_r n (U nil) h).
 assert (e:runs body 2 (gate n (U nil)) (stop n)) by reflexivity.
 last e. all:lia.
Qed.
Lemma score_of n : score (stop n) = 2*n+5.
Proof. unfold stop. rewrite scoreR,!count_ones. cbn [count]. lia. Qed.
Print Assumptions more.
Print Assumptions finish.
