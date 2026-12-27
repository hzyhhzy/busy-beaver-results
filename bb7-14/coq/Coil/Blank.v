From Coil Require Export Parity.

Lemma to_seed z : runs body (scan 2) (X 4 0 (R z)) (X 0 seed (R z)).
Proof. exact (arrive 2 z). Qed.
Local Opaque phase seed count1 count2 count3 scan.
Lemma batch1 : runs body (spent phase fee count1 seed)
   (X 0 seed (R (ones (2*seed+1) a1))) (X 0 first (R t2)).
Proof. rewrite size1,<-ones_cat. exact (cycles count1 seed t2). Qed.
Local Opaque first.
Lemma batch2 : runs body (spent phase fee count2 seed)
   (X 0 seed (R (ones (2*first+6) t3))) (X 0 second (R t3)).
Proof. rewrite size2. exact (cycles count2 seed t3). Qed.
Local Opaque second.
Lemma batch3 : runs body (spent phase fee count3 seed)
   (X 0 seed (R (ones (2*second+1) a3))) (X 0 final (R t4)).
Proof. rewrite size3,<-ones_cat. exact (cycles count3 seed t4). Qed.
Local Opaque final.
Definition tail_run :=
  cat (to_seed t1) (cat (gate_one seed)
    (cat (to_seed (ones (2*seed+1) a1)) (cat batch1
      (cat (gate_two first) (cat (to_seed (ones (2*first+6) t3)) (cat batch2
       (cat (gate_three second) (cat (to_seed (ones (2*second+1) a3))
         (cat batch3 (gate_end final)))))))))).
Lemma complete : runs body duration (blank K) (stop final).
Proof. exact (cat entry tail_run). Qed.
Lemma score_of n : score (stop n) = 2*n+14.
Proof.
 unfold stop. rewrite scoreR. cbn [count U].
 rewrite count0,count_ones. cbn [count]. lia.
Qed.
Local Opaque duration.
Theorem blank14 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+76<=duration.
Proof.
 pose proof (time_score tail_run) as H.
 rewrite score_of in H.
 change (2*final+14 <= 10+(scan 2 + ((6*seed+78) +
    (scan 2 + (spent phase fee count1 seed +
    ((6*first+84) + (scan 2 + (spent phase fee count2 seed +
     ((6*second+70) + (scan 2 +
       (spent phase fee count3 seed + (4*final+26)))))))))))) in H.
 unfold points,duration. lia.
Qed.
Print Assumptions blank14.
Print Assumptions margin.
