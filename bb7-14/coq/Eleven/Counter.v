From Eleven Require Export Price.
(* W alternates 4k+2 and 4k+3. An even input at height at least
   two therefore returns a counter of the form 4k+3. *)
Definition low n := exists k, n=4*k+2.
Definition high n := exists k, n=4*k+3.
Definition pairwise f := (forall n,low n->high (f n)) /\ (forall n,high n->low (f n)).
Lemma wstep i x : W (S i) (S x) = W i (W (S i) x).
Proof. reflexivity. Qed.
Lemma line x : W 1 x=3*x+5.
Proof. induction x; [reflexivity|rewrite wstep;change (W 1 x+3=3*S x+5);lia]. Qed.
Lemma swap1 : pairwise (W 1).
Proof.
  split;intros n [k ->];rewrite line.
  - exists (3*k+2);lia.
  - exists (3*k+3);lia.
Qed.
Lemma both i : pairwise (W (S i)) ->
     forall k, high (W (S(S i)) (2*k)) /\ low (W (S(S i)) (2*k+1)).
Proof.
  intros [ev od] k. induction k as [|k [Ha Hb]].
  - assert (Hh:high (W (S(S i)) 0)).
    { change (high (W (S i) 2)). apply ev. exists 0;reflexivity. }
    split; [exact Hh|]. change (low (W (S i) (W (S(S i)) 0))). auto.
  - replace (2*S k) with (S (2*k+1)) by lia.
    replace (S (2*k+1)+1) with (S (S (2*k+1))) by lia.
    rewrite !wstep. auto.
Qed.
Lemma paired i : pairwise (W (S i)).
Proof.
  induction i;[apply swap1|].
  split; intros n [k ->].
  - replace (4*k+2) with (2*(2*k+1)) by lia. apply (both i IHi (2*k+1)).
  - replace (4*k+3) with (2*(2*k+1)+1) by lia. apply (both i IHi (2*k+1)).
Qed.
Lemma on_even p k : 2<=p -> high (W p (2*k)).
Proof. destruct p as [|[|i]];intro H;try lia. apply (both i (paired i) k). Qed.
Lemma on_odd p k : 2<=p -> low (W p (2*k+1)).
Proof. destruct p as [|[|i]];intro H;try lia. apply (both i (paired i) k). Qed.
Lemma wodd p : exists m, W p 1=2*m.
Proof.
  destruct p as [|[|p]];[exists 2;reflexivity|exists 4;reflexivity|].
  destruct (on_odd (S(S p)) 0 ltac:(lia)) as [r Hr]. exists (2*r+1).
  change (W (S(S p)) 1=4*r+2) in Hr. lia.
Qed.
Local Opaque W.
Lemma second_height a b : high (W (2*a+1+2*b+1) (W (2*a) 1)).
Proof.
  destruct (wodd (2*a)) as [m ->]. apply on_even; lia.
Qed.
Lemma startup_parity : low (W 729 (W 548 38)).
Proof.
  destruct (on_even 548 19 ltac:(lia)) as [m Hm].
  change (W 548 38=4*m+3) in Hm. rewrite Hm.
  replace (4*m+3) with (2*(2*m+1)+1) by lia. apply on_odd;lia.
Qed.
Print Assumptions startup_parity.
