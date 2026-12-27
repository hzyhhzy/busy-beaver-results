From Spool Require Export Gates.
From Loom Require Export Parity.
From Shuttle Require Blank.
Lemma to_seed z : runs body (inner_time 2) (X 4 0 (R z)) (X 0 seed (R z)).
Proof. exact (arrive 2 z). Qed.
Lemma block0 : block before.
Proof. exact (Shuttle.Blank.sequential 2 seed (whole 2)). Qed.
Lemma block1 : block middle.
Proof. exact (Shuttle.Blank.sequential count1 seed (whole 2)). Qed.
Local Opaque before middle.
Lemma size1 : 2*before+4=3*count1+1.
Proof.
 destruct block0 as [j e]. exact (proj1 (residue before j e)).
Qed.
Lemma size2 : 2*middle+8=3*count2+2.
Proof.
 destruct block1 as [j e].
 pose proof (proj2 (residue middle j e)). unfold count2. lia.
Qed.
Local Transparent before middle.
Local Opaque turn seed count1 count2 inner_time.
Lemma setup : runs body (spent turn price 2 seed)
   (X 0 seed (R (ones 6 nil))) (X 0 before (R nil)).
Proof. exact (cycles 2 seed nil). Qed.
Local Opaque before.
Lemma batch1 : runs body (spent turn price count1 seed)
   (X 0 seed (R (ones (2*before+4) nil)))
   (X 0 middle (R (U nil))).
Proof. rewrite size1,<-ones_cat. exact (cycles count1 seed (U nil)). Qed.
Local Opaque middle.
Lemma batch2 : runs body (spent turn price count2 seed)
   (X 0 seed (R (ones (2*middle+8) nil)))
   (X 0 final (R (U (U nil)))).
Proof. rewrite size2,<-ones_cat. exact (cycles count2 seed (U (U nil))). Qed.
Local Opaque final.
Definition tail_run :=
  cat (to_seed (ones 6 nil)) (cat setup (cat (first before)
    (cat (to_seed (ones (2*before+4) nil)) (cat batch1
       (cat (second middle) (cat (to_seed (ones (2*middle+8) nil))
         (cat batch2 (end_here final)))))))).
Lemma complete : runs body duration (blank K) (stop final).
Proof. exact (cat entry tail_run). Qed.
Lemma score_of n : score (stop n) = 2*n+9.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque duration.
Theorem blank14 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+69<=duration.
Proof.
 pose proof (time_score tail_run) as H.
 rewrite score_of in H.
 change (2*final+9 <= 13+(inner_time 2 + (spent turn price 2 seed +
    ((6*before+67) + (inner_time 2 + (spent turn price count1 seed +
     ((10*middle+91) + (inner_time 2 +
       (spent turn price count2 seed + (4*final+16)))))))))) in H.
 unfold points,duration. lia.
Qed.
Print Assumptions size1.
Print Assumptions size2.
Print Assumptions blank14.
Print Assumptions margin.
