From Twelve Require Export Compare.
From L14 Require Export Paths.
From Loom Require Export Parity.

Lemma reload n : runs body (6*n+27) (X 0 n (R (c1 nil))) (X 0 0 (R (ones (2*n+6) nil))).
Proof.
 via (fork n (c1 nil)).
 assert (a:runs body 2 (CR (ones (2*n+6) nil) K (c1 nil))
                        (CL (ones (S (2*n+6)) nil) Mm nil)) by reflexivity.
 via a. via (backscan (S (2*n+6)) nil).
 assert (b:runs body 5 (CL nil Mm (ones (S (2*n+6)) nil))
                       (X 0 0 (R (ones (2*n+6) nil)))).
 { replace (2*n+6) with (S (2*n+5)) by lia. reflexivity. }
 last b. all:lia.
Qed.
Definition stop n := CR (ones (2*n+7) nil) Z nil.
Lemma end_here n : runs body (4*n+14) (X 0 n (R nil)) (stop n).
Proof.
 via (fork n nil).
 unfold stop. replace (2*n+7) with (S(2*n+6)) by lia.
 assert (e:runs body 1 (CR (ones (2*n+6) nil) K nil)
                        (CR (ones (S(2*n+6)) nil) Z nil)) by reflexivity.
 last e. all:lia.
Qed.
Lemma suffix k n : runs body (fees k n 14) (X 0 n (R (ones (3*k) nil)))
                   (stop (Nat.iter k turn n)).
Proof. exact (cat (cycles k n nil) (end_here _)). Qed.
Lemma to_seed z : runs body (inner_time 3) (X 6 0 (R z)) (X 0 seed14 (R z)).
Proof. unfold seed14. exact (arrive 3 z). Qed.
Local Opaque turn turns14 seed14 inner_time.
Lemma join14 : runs body (fees turns14 0 14)
   (X 0 0 (R (ones (2*seed14+6) nil))) (stop value14).
Proof. rewrite size14. exact (suffix _ _). Qed.
Lemma complete : runs body time14 (blank B) (stop value14).
Proof.
 exact (cat entry (cat (to_seed (U nil)) (cat (reload seed14) join14))).
Qed.
Lemma score_of n : score (stop n) = 2*n+7.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque time14 value14.
Theorem blank14 : achieves standard time14 score14.
Proof.
 exists (translate rename false (stop value14)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Print Assumptions reload.
Print Assumptions blank14.
