From Higher Require Export Tape Levels Upper.
(* The lowercase hierarchy linked from Champions uses x applications, starting at x. *)
Fixpoint rank (g:nat->nat) (i x:nat) :=
  match i with 0=>g x | S j=>Nat.iter x (rank g j) x end.
Definition f := rank S.
Definition omega x := f x x.
Definition plus := rank omega.
Definition next := plus 1.
Definition two := plus 2.
Definition twice x := plus x x.

Lemma below_it (g h:nat->nat) : (forall x,g x<=h x) -> mono h ->
    forall n x y, x<=y -> Nat.iter n g x<=Nat.iter n h y.
Proof.
 intros Le M n x y H. induction n; [exact H|].
 change (g (Nat.iter n g x)<=h (Nat.iter n h y)).
 exact (Nat.le_trans _ _ _ (Le _) (M _ _ IHn)).
Qed.
Lemma below_rank (g h:nat->nat) : (forall x,g x<=h x) -> mono h -> fast 1 h ->
    forall i x y, x<=y -> rank g i x<=rise h i y.
Proof.
 intros Le M F i. induction i; intros x y H.
 - exact (Nat.le_trans _ _ _ (Le _) (M _ _ H)).
 - cbn [rank rise]. eapply Nat.le_trans with (Nat.iter x (rise h i) y).
   + apply below_it. 
     * intro t. apply IHi;lia.
     * apply rise_mono;assumption.
     * assumption.
   + apply (iter_rank _ 1);[apply rise_fast;assumption|lia].
Qed.
Lemma below_nat i x y : x<=y -> f i x<=Fin i y.
Proof. apply below_rank;[auto|exact succ_mono|exact succ_fast]. Qed.
Lemma below_omega x : omega x<=Fw x.
Proof. apply below_nat;lia. Qed.
Lemma below_plus i x y : x<=y -> plus i x<=FwN i y.
Proof. exact (below_rank _ _ below_omega Fw_mono Fw_fast i x y). Qed.
Lemma below_next x y : x<=y -> next x<=FwN 1 y.
Proof. apply below_plus. Qed.
Lemma below_two x y : x<=y -> two x<=FwN 2 y.
Proof. apply below_plus. Qed.
Lemma below_twice x y : x<=y -> twice x<=Fww y.
Proof.
 intro H. exact (Nat.le_trans _ _ _ (below_plus x x x (Nat.le_refl _)) (Fww_mono _ _ H)).
Qed.
Print Assumptions below_twice.
