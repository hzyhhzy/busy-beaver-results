From Eleven Require Export Start.

Lemma first_round n p b : exists m a c, fees c4 (FwN 2) 1
   (row p b (pairs (2*n) mark)) (row a c (pairs (2*m) last_mark)).
Proof.
  destruct (stock_iter n p b mark) as [x [y Li]].
  destruct (mid_fee x y) as [u [m Lm]].
  destruct (new_stock u m) as [a [c Lf]].
  exists m,a,c. apply (one_stock (n+(1+1))).
  - thenfee Li. thenfee Lm. endfee Lf.
  - rewrite score_row,score_pairs. intros;lia.
Qed.
Lemma second_round m p b : exists a c, fees c4 (FwN 2) 1
   (row p b (pairs (2*m) last_mark)) (done a c).
Proof.
  destruct (stock_iter m p b last_mark) as [x [y Li]].
  exists (2*x+1),(4*y+5). apply (one_stock (m+1)).
  - thenfee Li. endfee (last_stock x y).
  - rewrite score_row,score_pairs. intros;lia.
Qed.

Lemma after_start n p b : exists a c, fees c4 (FwN 2) 2
   (row p b (pairs (2*n) mark)) (done a c).
Proof.
  destruct (first_round n p b) as [m [x [y L1]]].
  destruct (second_round m x y) as [a [c L2]].
  exists a,c. thenfee L1. endfee L2.
Qed.
Print Assumptions after_start.
