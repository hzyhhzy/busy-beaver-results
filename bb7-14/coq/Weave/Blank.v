From Coil Require Export Parity.
From Weave Require Export Gates.
Lemma returned n : residue1 (turn n).
Proof.
 unfold turn,ret. replace (n+2) with (S (n+1)) by lia.
 apply end_mod.
Qed.
Lemma reloads k n z :
 runs body (spent batch price k n) (X 0 n (R (c0 (ones k z))))
                            (X 0 (Nat.iter k batch n) (R (c0 z))).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 cbn [ones]. rewrite <-c1_comm. exact (cat (IHk _) (again _ z)).
Qed.
Local Opaque batch turn price fee.
Lemma beginning :
 runs body (99+base_fee 0) (blank L) (X 0 7 (R (c0 (ones 8 (R nil))))).
Proof. exact (cat entry (seven _)). Qed.
Lemma batches : runs body (spent batch price 8 7)
    (X 0 7 (R (c0 (ones 8 (R nil))))) (X 0 before (R (V (U nil)))).
Proof. exact (reloads 8 7 (R nil)). Qed.
Lemma all : runs body (spent batch price 8 7+(fee before+(6*final+25)))
   (X 0 7 (R (c0 (ones 8 (R nil))))) (stop final).
Proof. exact (cat batches (cat (cycle before (U nil)) (finish _ (returned before)))). Qed.
Local Opaque before final.
Lemma complete : runs body duration (blank L) (stop final).
Proof. exact (cat entry (cat (seven _) all)). Qed.
Lemma score_of n : score (stop n) = 2*n+8.
Proof.
 unfold stop. rewrite scoreR,count0,count_ones. cbn [count R c0]. lia.
Qed.
Local Opaque duration.
Theorem blank14 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+99<=duration.
Proof.
 pose proof (time_score (cat (seven _) all)) as h.
 rewrite score_of in h. unfold points,duration. lia.
Qed.
Print Assumptions reloads.
Print Assumptions blank14.
Print Assumptions margin.
