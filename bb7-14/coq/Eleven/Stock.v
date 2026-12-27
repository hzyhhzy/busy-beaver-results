From Eleven Require Export Lift.

Lemma one_block n x y : fees c4 Fw n x y ->
   (forall b, 4*score x+64<=b -> n<=b+1) -> fees c4 (FwN 1) 1 x y.
Proof. intros L B. apply fees_one. exact (raise_one c4 Fw 0 n x y Fw_fast L B). Qed.
Lemma one_stock n x y : fees c4 (FwN 1) n x y ->
   (forall b, 4*score x+64<=b -> n<=b+1) -> fees c4 (FwN 2) 1 x y.
Proof. intros L B. apply fees_one. exact (raise_one c4 Fw 1 n x y Fw_fast L B). Qed.
Lemma use_two p b z : exists a c,
   fees c4 (FwN 1) 1 (row p b (pairs 2 z)) (row a c z).
Proof.
  destruct (climb_odd p (2*b+2) (c0 z)) as [x [y Lp]].
  exists (x+b+1),y. apply (one_block (1+(1+7*p+7))).
  - unfold row. replace (4*b+5) with (2*(2*b+2)+1) by lia.
    thenfee (stock_fee _ _ _).
    replace (2*(x+b+1)+1) with (2*x+1+(2*b+2)) by lia.
    endfee Lp.
  - rewrite score_row; intros; lia.
Qed.

Lemma stock_iter n p b z : exists x y,
   fees c4 (FwN 1) n (row p b (pairs (2*n) z)) (row x y z).
Proof.
  revert p b. induction n as [|n IH]; intros p b.
  - exists p,b; apply fees_nil.
  - destruct (use_two p b (pairs (2*n) z)) as [a [c Lu]].
    destruct (IH a c) as [x [y Li]]. exists x,y.
    replace (2*S n) with (2+2*n) by lia. rewrite <-pairs_plus.
    thenfee Lu. endfee Li.
Qed.

Definition mark := c1 (c1 nil).
Definition mid p b := yy (2*p) (4*b+5) (c1 nil).
Lemma mid_fee p b : exists a c,
   fees c4 (FwN 1) 1 (row p b mark) (mid a c).
Proof.
  destruct (climb_odd p (S (2*b+2)) (c1 nil)) as [x [y Lp]].
  exists (x+b+2),y. apply (one_block (1+(1+7*p+7))).
  - unfold row,mark,mid. replace (4*b+5) with (2*(2*b+2)+1) by lia.
    thenfee (second_fee _ _).
    replace (2*(x+b+2)) with (2*x+1+S(2*b+2)) by lia. endfee Lp.
  - rewrite score_row; intros; lia.
Qed.
Definition last_mark := pairs 1 nil.
Lemma new_stock p b : exists x y,
   fees c4 (FwN 1) 1 (mid p b) (row x y (pairs (2*b) last_mark)).
Proof.
  destruct (climb_even p (pairs (S (2*b)) nil)) as [x [y Lp]]. exists x,y.
  apply (one_block (1+(1+7*p))).
  - unfold mid,last_mark. replace (4*b+5) with (2*(2*b)+5) by lia.
    thenfee (third_fee _ _). rewrite pairs_plus, Nat.add_1_r. endfee Lp.
  - unfold mid; rewrite score_y; intros; lia.
Qed.
Lemma last_stock p b : fees c4 (FwN 1) 1
    (row p b last_mark) (done (2*p+1) (4*b+5)).
Proof. apply (one_block 1); [apply terminal_fee|intros;lia]. Qed.
Print Assumptions stock_iter.
Print Assumptions new_stock.
