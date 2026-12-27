From Weave Require Export Results.
From Helix Require Export Results.
From Braid Require Export Parity.

Local Opaque descend scan_cost count0 after cost.
Lemma close1 n : runs body (end_cost n 29) (X 0 (after n) (R (residual nil)))
                              (X 0 (batch n) (R (ones 2 nil))).
Proof. exact (cat (end1 _) (arrive (after n+2) _)). Qed.
Lemma close2 n : runs body (end_cost n 37) (X 0 (after n) (R (residual (U nil))))
                              (X 0 (batch n) (R (ones 4 nil))).
Proof. exact (cat (end2 _) (arrive (after n+2) _)). Qed.
Lemma start : runs body (scan_cost 2) (X 4 0 (R (U nil))) (X 0 seed (R (U nil))).
Proof. exact (arrive 2 _). Qed.
Local Opaque seed turn batch end_cost.
Lemma round1 : runs body (cost seed+end_cost seed 29) (X 0 seed (R (U nil)))
                    (X 0 first (R (ones 2 nil))).
Proof. exact (cat (reload seed nil (size _ seed_good)) (close1 _)). Qed.
Lemma round2 : runs body (cost first+end_cost first 37) (X 0 first (R (ones 2 nil)))
                    (X 0 second (R (ones 4 nil))).
Proof. exact (cat (reload first (U nil) (size _ (batch_good seed))) (close2 _)). Qed.
Lemma round3 : runs body (cost second+(4*final+14)) (X 0 second (R (ones 4 nil)))
                    (stop final).
Proof. exact (cat (reload second (ones 3 nil) (size _ (batch_good first))) (end3 _)). Qed.
Local Opaque first second final.
Definition path:=cat start (cat round1 (cat round2 round3)).
Lemma complete : runs body duration (blank K) (stop final).
Proof. exact (cat init path). Qed.
Local Opaque duration.
Theorem blank13 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+31<=duration.
Proof.
 pose proof (time_score path) as h. rewrite score_of in h.
 change (2*final+8<=6+(scan_cost 2+((cost seed+end_cost seed 29)+
 ((cost first+end_cost first 37)+(cost second+(4*final+14)))))) in h.
 unfold duration,points. lia.
Qed.
Print Assumptions round3.
Print Assumptions blank13.
Print Assumptions margin.
