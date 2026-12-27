From Higher Require Import Core.
From Cord Require Export Return.

Lemma scan k l z : runs body (2*k) (CR l J (zeros (2*k) z)) (CR (ones (2*k) l) J z).
Proof.
 revert l. induction k;intro l;[reflexivity|].
 replace (2*S k) with (S(S(2*k))) by lia.
 assert (a:runs body 2 (CR l J (zeros (S(S(2*k))) z))
                           (CR (c1(c1 l)) J (zeros (2*k) z))).
 { cbn [zeros]. destruct (zeros (2*k) z);reflexivity. }
 via a. cbn [ones]. rewrite <- !c1_comm. last (IHk _). all:lia.
Qed.
Lemma gate_v n z : runs body (4*n+8) (X 0 n (V z)) (X (S (2*n)) 0 (R z)).
Proof.
 via (after_v _ _ _).
 assert (a:runs body (2*S n) (CL nil J (zeros (2*n+1) (c1 (c1 z))))
                              (CR (ones (2*S n) nil) J (c1 (c1 z)))).
 { pose proof (scan (S n) nil (c1(c1 z))) as h.
   replace (2*S n) with (S (2*n+1)) in * by lia. cbn [zeros] in h. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a. replace (2*S n) with (S(S(2*n))) by lia.
 assert (e:runs body 2 (CR (ones (S(S(2*n))) nil) J (c1 (c1 z)))
                      (X (S(2*n)) 0 (R z))) by reflexivity.
 last e. all:lia.
Qed.
Definition gate n z := CR (ones 3 (ones (2*n) nil)) K (c1 z).
Lemma gate_r n z : runs body (4*n+7) (X 0 n (R z)) (gate n z).
Proof.
 via (after_r _ _ _).
 assert (a:runs body (2*S n) (CL nil J (zeros (2*n+2) (c1 z)))
                              (CR (ones (2*S n) nil) J (R z))).
 { pose proof (scan (S n) nil (R z)) as h.
   unfold R in h. rewrite c0_comm in h. replace (2*S n) with (2*n+2) in * by lia. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a. replace (2*S n) with (S(S(2*n))) by lia.
 assert (e:runs body 1 (CR (ones (S(S(2*n))) nil) J (R z))
                      (gate n z)) by reflexivity.
 last e. all:lia.
Qed.
