From Twelve Require Export Compare.
From Jump Require Export Paths.
From Loom Require Export Parity.
From Shuttle Require Blank.

Lemma prepare k : runs body (k+27) (CL (ones (S(S k)) nil) Mm (c1 nil))
                                     (X 2 0 (R (ones k nil))).
Proof.
 via (backscan (S(S k)) (c1 nil)). rewrite c1_comm.
 assert (b:runs body 11 (CL nil Mm (c1 (ones (S(S k)) nil)))
                       (X 0 0 (ones 2 (R (ones k nil))))) by reflexivity.
 via b. last (Jump.Motion.incs0 2 0 (R (ones k nil))). all:unfold ut;lia.
Qed.
Lemma first n : runs body (6*n+47) (X 0 n (R (U nil))) (X 2 0 (R (ones (2*n+5) nil))).
Proof.
 via (fork n (U nil)).
 assert (a:runs body 2 (CR (ones (2*n+6) nil) K (U nil))
                       (CL (ones (S(2*n+6)) nil) Mm (c1 nil))) by reflexivity.
 via a. replace (2*n+6) with (S(2*n+5)) by lia.
 last (prepare (2*n+5)). all:lia.
Qed.

Lemma second n : runs body (6*n+51) (X 0 n (R (U (U nil))))
                               (X 2 0 (R (ones (2*n+6) nil))).
Proof.
 via (fork n (U (U nil))).
 assert (a:runs body 5 (CR (ones (2*n+6) nil) K (U (U nil)))
                     (CL (ones (S(S(2*n+6))) nil) Mm (c1 nil))) by reflexivity.
 via a. last (prepare (2*n+6)). all:lia.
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
Lemma to_seed z : runs body (inner_time 1) (X 2 0 (R z)) (X 0 seed13 (R z)).
Proof. unfold seed13. exact (arrive 1 z). Qed.
Local Opaque turn turns13 seed13 inner_time value13.
Lemma size1 : 2*seed13+5=3*turns13+2.
Proof. pose proof size13. lia. Qed.
Lemma size2 : 2*value13+6=3*count2+3.
Proof. pose proof Shuttle.Blank.size2. unfold count2. lia. Qed.
Local Transparent value13.
Local Opaque Shuttle.Tables.count2.
Lemma first_batch : runs body (spent turn price turns13 seed13)
   (X 0 seed13 (R (ones (2*seed13+5) nil)))
   (X 0 value13 (R (U (U nil)))).
Proof. rewrite size1,<-ones_cat. exact (cycles turns13 seed13 (U (U nil))). Qed.
Local Opaque value13.
Lemma second_batch : runs body (spent turn price count2 seed13)
   (X 0 seed13 (R (ones (2*value13+6) nil)))
   (X 0 final (R (U (U (U nil))))).
Proof.
 rewrite size2,<-ones_cat.
 exact (cycles Shuttle.Tables.count2 seed13 (U(U(U nil)))).
Qed.
Local Opaque final.
Definition tail_run :=
  cat (to_seed (U nil)) (cat (first seed13)
    (cat (to_seed (ones (2*seed13+5) nil)) (cat first_batch
       (cat (second value13) (cat (to_seed (ones (2*value13+6) nil))
         (cat second_batch (cat (cycle final nil) (end_here (turn final))))))))).
Lemma complete : runs body duration (blank L) (stop (turn final)).
Proof. exact (cat entry tail_run). Qed.
Lemma score_of n : score (stop n) = 2*n+7.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque duration.
Theorem blank14 : achieves standard duration points.
Proof.
 exists (translate rename false (stop (turn final))).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Print Assumptions second.
Print Assumptions size2.
Print Assumptions blank14.
