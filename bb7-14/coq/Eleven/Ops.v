From Eleven Require Export Counter.

Definition bank p z := CL (blocks p) I (pairs 2 z).
Definition entry p b z := yy p b (c0 z).
Definition phase0 p b k z := yy p (b+2) (zeros k z).
Lemma append2 i z : pairs i (pairs 2 z)=pairs 2 (pairs i z).
Proof. rewrite !pairs_plus. f_equal;lia. Qed.
Lemma start_i l z : runs c4 3 (CR l I (c0 (c0 z))) (CL l I (c1 (c1 z))).
Proof. destruct l,z;reflexivity. Qed.
Lemma add_stock l z : runs c4 8 (CR (c1 l) I (c0 (pairs 2 z)))
      (CL l I (pairs 2 (c0 (c0 z)))).
Proof. destruct l,z;reflexivity. Qed.
Lemma stock_step p m z : runs c4 (2*m+8)
      (entry p (2*m+1) (pairs 2 z)) (bank p (pairs m (c0 (c0 z)))).
Proof.
  unfold entry,yy,bank. replace (2*m+1) with (S (2*m)) by lia.
  via (add_stock (ones (2*m) (blocks p)) z).
  rewrite <-append2. last (leftI m _ _). all:lia.
Qed.
Lemma convert p z : runs c4 (8*p)
    (bank p z) (bank 0 (zeros (2*p) z)).
Proof.
  revert z. induction p;intros z; [reflexivity|].
  unfold bank at 1. cbn [blocks]. via (add_stock (blocks p) z).
  replace (2*S p) with (2*p+2) by lia. rewrite <-zeros_cat. last (IHp _). all:lia.
Qed.
Lemma restart z : runs c4 28 (bank 0 z) (yy 1 5 (c0 z)).
Proof. destruct z;reflexivity. Qed.
Lemma transfer p z : runs c4 (8*p+28) (bank p z) (phase0 1 3 (2*p+1) z).
Proof.
  via (convert p z). unfold phase0. replace (2*p+1) with (S (2*p)) by lia.
  last (restart _).
Qed.
Lemma fresh p m : runs c4 (2*m+7)
    (yy p (2*m+4) nil) (bank p (pairs m (c1 (c1 nil)))).
Proof.
  unfold yy,bank. replace (2*m+4) with (2*(m+2)) by lia.
  via (start_i (ones (2*(m+2)) (blocks p)) nil).
  rewrite <-append2,pairs_plus. last (leftI (m+2) _ _). all:lia.
Qed.
Lemma back2 l : runs c4 20 (CR (c1 l) I (c0 (c1 (c1 nil))))
                  (CL l I (pairs 3 (c0 (c1 nil)))).
Proof. destruct l;reflexivity. Qed.
Lemma second p m : runs c4 (2*m+20)
    (entry p (2*m+1) (c1 (c1 nil)))
    (bank p (pairs (S m) (c0 (c1 nil)))).
Proof.
  unfold entry,yy,bank. replace (2*m+1) with (S (2*m)) by lia.
  via (back2 (ones (2*m) (blocks p))).
  rewrite pairs_plus. replace (2+S m) with (m+3) by lia. rewrite <-pairs_plus.
  last (leftI m _ _). all:lia.
Qed.
Lemma third p m : runs c4 (2*m+6)
    (yy p (2*m+5) (c1 nil)) (bank p (pairs (S m) nil)).
Proof.
  unfold yy,bank. replace (2*m+5) with (1+2*(m+2)) by lia.
  change (CR (ones (1+2*(m+2)) (blocks p)) I (c1 nil))
      with (CL (ones (S(S(2*(m+2)))) (blocks p)) I nil).
  replace (S(S(2*(m+2)))) with (2*(m+3)) by lia.
  rewrite pairs_plus. replace (2+S m) with (m+3) by lia.
  last (leftI (m+3) _ _). all:lia.
Qed.
Lemma terminal p u : runs c4 4 (entry p u (pairs 1 nil))
       (CR (ones (u+4) (blocks p)) Z nil).
Proof.
  unfold entry,yy. replace (u+4) with (4+u) by lia.
  rewrite <-ones_cat. destruct (ones u (blocks p));reflexivity.
Qed.
Lemma begin_old : runs c4 56 (blank J) (xx 2 4 (c1 nil)).
Proof. reflexivity. Qed.
Print Assumptions transfer.
Print Assumptions begin_old.
