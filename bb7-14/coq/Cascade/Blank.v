From Weave Require Export Results.
From Cascade Require Export Gates.

Local Opaque batch turn batch_price fee.
Lemma first : runs body (batch_price 7) (X 0 7 (R (R nil))) (X 0 seed (R (U nil))).
Proof. exact (again 7 (U nil)). Qed.
Lemma packet : runs body (6*seed+55) (X 0 seed (R (U nil)))
       (X 0 0 (V (R (zeros quantity last_word)))).
Proof. exact (generate seed). Qed.
Local Opaque seed quantity.
Lemma loaded : runs body (spent batch batch_price quantity 7)
  (X 0 7 (R (zeros quantity last_word))) (X 0 final (R last_word)).
Proof. exact (batches quantity 7 last_word). Qed.
Local Opaque final.
Definition tail_run := cat (seven _) (cat first (cat packet (cat (seven _)
                      (cat loaded (finish final))))).
Lemma complete : runs body duration (blank L) (stop final).
Proof. exact (cat entry tail_run). Qed.
Lemma score_of n : score (stop n)=2*n+9.
Proof. unfold stop. rewrite scoreR,count_ones,count0,count_ones. cbn [count]. lia. Qed.
Local Opaque duration.
Theorem blank14 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+27<=duration.
Proof.
 pose proof (time_score tail_run) as h. rewrite score_of in h.
 unfold points,duration. lia.
Qed.
Print Assumptions loaded.
Print Assumptions blank14.
Print Assumptions margin.
