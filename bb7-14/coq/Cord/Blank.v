From Cord Require Export Boot.

Local Opaque seed turn back width Braid.Paths.count0 cost0.
Lemma first_ok : good first. Proof. apply good_width. Qed.
Lemma second_ok : good second. Proof. apply good_width. Qed.
Lemma third_ok : good third. Proof. apply good_width. Qed.
Local Opaque first second third final.
Lemma run1 n (ok:good n) :
 runs body (6*n+32+cost0 (Braid.Paths.count0 n)) (X 0 n (R (ones 2 nil)))
     (X 0 (width (Braid.Paths.count0 n)) (R (V (U nil)))).
Proof.
 via (gate_r n _). via (eleven n nil).
 replace (2*n+1) with (3*Braid.Paths.count0 n+2) by (pose proof (size _ ok);lia).
 rewrite <-zeros_cat. last (do_batch (Braid.Paths.count0 n) (V (U nil))). all:lia.
Qed.
Definition group1:=run1 seed seed_good.
Lemma run2 n (ok:good n) :
 runs body (10*n+54+cost0 (S(Braid.Paths.count0 n))) (X 0 n (R (V (U nil))))
     (X 0 (width (S(Braid.Paths.count0 n))) (R (V (ones 2 nil)))).
Proof.
 via (gate_r n _). via (extend n nil). via (ten (n+2) nil).
 replace (2*(n+2)) with (3*S(Braid.Paths.count0 n)+2) by (pose proof (size _ ok);lia).
 rewrite <-zeros_cat. last (do_batch (S(Braid.Paths.count0 n)) (V (ones 2 nil))). all:lia.
Qed.
Definition group2:=run2 first first_ok.
Lemma run3 n (ok:good n) :
 runs body (10*n+56+cost0 (S(S(Braid.Paths.count0 n)))) (X 0 n (R (V (ones 2 nil))))
     (X 0 (width (S(S(Braid.Paths.count0 n)))) (R (U nil))).
Proof.
 via (gate_r n _). via (extend n (U nil)). via (eleven (n+2) nil).
 replace (2*(n+2)+1) with (3*S(S(Braid.Paths.count0 n))) by (pose proof (size _ ok);lia).
 last (do_batch (S(S(Braid.Paths.count0 n))) (U nil)). all:lia.
Qed.
Definition group3:=run3 second second_ok.
Lemma run4 n (ok:good n) :
 runs body (6*n+30+cost0 (Braid.Paths.count0 n)) (X 0 n (R (U nil)))
     (X 0 (width (Braid.Paths.count0 n)) (R (R (U nil)))).
Proof.
 via (gate_r n _). via (ten n nil).
 replace (2*n) with (3*Braid.Paths.count0 n+1) by (pose proof (size _ ok);lia).
 rewrite <-zeros_cat. last (do_batch (Braid.Paths.count0 n) (R (U nil))). all:lia.
Qed.
Definition group4:=run4 third third_ok.
Local Transparent first second third final.
Definition route:=cat (reset (ones 2 nil))
 (cat group1 (cat group2 (cat group3 (cat group4 (halt final))))).
Lemma complete : runs body duration (blank D) (stop final).
Proof. exact (cat init route). Qed.
Local Opaque duration.
Theorem blank13 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Local Opaque first second third final.
Lemma margin : points+29<=duration.
Proof.
 pose proof (time_score route) as h. rewrite score_of in h.
 change (2*final+6<=5+(back 0+
 ((6*seed+32+cost0 (Braid.Paths.count0 seed))+
  ((10*first+54+cost0 (S(Braid.Paths.count0 first)))+
   ((10*second+56+cost0 (S(S(Braid.Paths.count0 second))))+
    ((6*third+30+cost0 (Braid.Paths.count0 third))+(4*final+10))))))) in h.
 unfold duration,points. lia.
Qed.
Print Assumptions group3.
Print Assumptions group4.
Print Assumptions blank13.
Print Assumptions margin.
