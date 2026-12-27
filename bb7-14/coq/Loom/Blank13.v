From Twelve Require Export Compare.
From L13 Require Export Paths.
From Loom Require Export Parity.

Lemma reload n : runs body (6*n+43) (X 0 n (R nil)) (X 2 0 (R (ones (2*n+4) nil))).
Proof.
 via (fork n nil).
 assert (a:runs body 1 (CR (ones (2*n+6) nil) K nil)
                       (CL (ones (2*n+6) nil) Mm (c1 nil))) by reflexivity.
 via a. via (backscan (2*n+6) (c1 nil)).
 rewrite c1_comm. replace (2*n+6) with (S(S(2*n+4))) by lia.
 assert (b:runs body 9 (CL nil Mm (c1 (ones (S(S(2*n+4))) nil)))
                       (X 0 0 (ones 2 (R (ones (2*n+4) nil))))) by reflexivity.
 via b. last (L13.Motion.incs0 2 0 (R (ones (2*n+4) nil))). all:unfold ut;lia.
Qed.
Definition stop n := CR (ones (2*n+8) nil) Z nil.
Lemma end_here n : runs body (4*n+15) (X 0 n (R (c1 nil))) (stop n).
Proof.
 via (fork n (c1 nil)).
 unfold stop. replace (2*n+8) with (S(S(2*n+6))) by lia.
 assert (e:runs body 2 (CR (ones (2*n+6) nil) K (c1 nil))
                        (CR (ones (S(S(2*n+6))) nil) Z nil)) by reflexivity.
 last e. all:lia.
Qed.
Lemma suffix k n : runs body (fees k n 15) (X 0 n (R (ones (3*k+1) nil)))
                   (stop (Nat.iter k turn n)).
Proof. rewrite <-ones_cat. exact (cat (cycles k n (c1 nil)) (end_here _)). Qed.
Lemma to_seed z : runs body (inner_time 1) (X 2 0 (R z)) (X 0 seed13 (R z)).
Proof. unfold seed13. exact (arrive 1 z). Qed.
Local Opaque turn turns13 seed13 inner_time.
Lemma join13 : runs body (fees turns13 seed13 15)
   (X 0 seed13 (R (ones (2*seed13+4) nil))) (stop value13).
Proof. rewrite size13. exact (suffix _ _). Qed.
Lemma complete : runs body time13 (blank Mm) (stop value13).
Proof.
 exact (cat entry (cat (to_seed nil) (cat (reload seed13)
       (cat (to_seed (ones (2*seed13+4) nil)) join13)))).
Qed.
Lemma score_of n : score (stop n) = 2*n+8.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque time13 value13.
Theorem blank13 : achieves standard time13 score13.
Proof.
 exists (translate rename false (stop value13)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Print Assumptions reload.
Print Assumptions blank13.
