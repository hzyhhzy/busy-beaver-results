From Flare Require Export Grow.
From Braid Require Export Paths.
From Higher Require Firm.

Definition even n:=exists m,n=2*m.
Definition good n:=exists m,n=3*m+2.
Lemma odd_even i x : even x -> even (chain add2 i x).
Proof.
 revert x. induction i; intros x h.
 - destruct h as [y e]. exists (S y). change (x+2=2*S y). lia.
 - rewrite next. unfold value. apply IHi.
   clear h. induction x;[exists 0;reflexivity|apply IHi;assumption].
Qed.
Lemma w3 x : chain add2 1 x=2*x+2.
Proof.
 induction x;[reflexivity|].
 change (chain add2 1 x+2=2*S x+2). lia.
Qed.
Lemma s5 x : down add2 add2 2 x=2*chain add2 2 x+4.
Proof.
 change (chain add2 1 (chain add2 2 x)+2=2*chain add2 2 x+4).
 rewrite w3. lia.
Qed.
Lemma s5_double x : down add2 add2 2 (S x)=2*down add2 add2 2 x.
Proof.
 rewrite !s5.
 change (2*chain add2 1 (chain add2 2 x)+4=2*(2*chain add2 2 x+4)).
 rewrite w3. lia.
Qed.
Lemma five x : even x -> good (down add2 add2 2 x).
Proof.
 intros [y e]. subst x. induction y;[exists 2;reflexivity|].
 replace (2*S y) with (S(S(2*y))) by lia. rewrite !s5_double.
 destruct IHy as [r e]. exists (4*r+2). lia.
Qed.
Lemma odd_good i x : even x -> good (down add2 add2 (S(S i)) x).
Proof.
 revert x. induction i as [|i IH]; intros x h;[exact (five x h)|].
 apply IH. exact (odd_even (S(S(S i))) x h).
Qed.
Lemma diag_good x : 2<=x -> good (diag x).
Proof.
 destruct x as [|[|x]];intro h;[lia|lia|].
 apply odd_good. exists 0. reflexivity.
Qed.
Lemma fast : Levels.fast 2 diag.
Proof. exact Flare.Amounts.diag_fast. Qed.
Local Opaque diag.
Lemma even_end x : 1<=x -> good (down diag idle 1 x).
Proof.
 destruct x;intro h;[lia|].
 change (good (diag (chain diag 1 x))).
 apply diag_good. pose proof (Firm.lfast _ fast 1 x). unfold chain. lia.
Qed.
Lemma end_good i x : good (down diag idle (S(S i)) x).
Proof.
 revert x. induction i;intro x.
 - apply even_end. pose proof (Firm.lfast _ fast 2 x).
   change (x+2<=value diag 1 x) in H. lia.
 - apply IHi.
Qed.
Lemma seed_good : good seed.
Proof. exact (end_good 0 0). Qed.
Lemma turn_good x : good (turn x).
Proof. unfold turn,descend. replace (x+2) with (S(S x)) by lia. apply end_good. Qed.
Lemma batch_good x : good (batch x).
Proof. apply turn_good. Qed.
Lemma size x : good x -> 2*x=3*count0 x+1.
Proof.
 intros [k e]. unfold count0.
 assert (h:(2*x-1)/3=2*k+1) by (symmetry;apply Nat.div_unique with (r:=0);lia).
 lia.
Qed.
Print Assumptions diag_good.
Print Assumptions seed_good.
Print Assumptions turn_good.
Print Assumptions size.
