From Higher Require Import Core.
From Helix Require Export Return.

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

Definition word0:=zeros 4 (ones 2 nil).
Definition word1:=ones 2 (c0 (ones 2 nil)).
Definition word2:=ones 2 word0.
Definition word3:=zeros 5 (ones 2 nil).
Definition word4:=ones 2 (V (ones 2 nil)).
Definition stop n:=CR (c1 (zeros 4 (ones 6 (ones (2*n) nil)))) Z nil.
Definition mark n w:=X (2*S n) 0 (R w).
Lemma window0 n : runs body 26 (gate n word0) (mark n word1).
Proof. unfold mark. replace (2*S n) with (S(S(2*n))) by lia. reflexivity. Qed.
Lemma step0 n : runs body (4*n+33) (X 0 n (R word0)) (mark n word1).
Proof. via (gate_r n word0). last (window0 n). all:lia. Qed.
Lemma window1 n : runs body 120 (gate n word1) (mark n word2).
Proof. unfold mark. replace (2*S n) with (S(S(2*n))) by lia. reflexivity. Qed.
Lemma step1 n : runs body (4*n+127) (X 0 n (R word1)) (mark n word2).
Proof. via (gate_r n word1). last (window1 n). all:lia. Qed.
Lemma window2 n : runs body 80 (gate n word2) (mark n word3).
Proof. unfold mark. replace (2*S n) with (S(S(2*n))) by lia. reflexivity. Qed.
Lemma step2 n : runs body (4*n+87) (X 0 n (R word2)) (mark n word3).
Proof. via (gate_r n word2). last (window2 n). all:lia. Qed.
Lemma window3 n : runs body 26 (gate n word3) (mark n word4).
Proof. unfold mark. replace (2*S n) with (S(S(2*n))) by lia. reflexivity. Qed.
Lemma step3 n : runs body (4*n+33) (X 0 n (R word3)) (mark n word4).
Proof. via (gate_r n word3). last (window3 n). all:lia. Qed.
Lemma window4 n : runs body 64 (gate n word4) (stop n).
Proof. reflexivity. Qed.
Lemma step4 n : runs body (4*n+71) (X 0 n (R word4)) (stop n).
Proof. via (gate_r n word4). last (window4 n). all:lia. Qed.
Lemma score_of n : score (stop n)=2*n+7.
Proof.
 unfold stop. rewrite scoreR. change (1+count (zeros 4 (ones 6 (ones (2*n) nil)))+0=2*n+7).
 rewrite count_zeros,!count_ones. cbn [count]. lia.
Qed.
Print Assumptions gate_v.
Print Assumptions gate_r.
Print Assumptions step4.
Print Assumptions score_of.
