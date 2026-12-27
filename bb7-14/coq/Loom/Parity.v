From Loom Require Export Steps.

Definition block n := exists a,n=6*a.
Lemma zero_block : block 0.
Proof. now exists 0. Qed.
Lemma keep_block f : (forall x,block x -> block (f x)) ->
  forall k,block (Nat.iter k f 0).
Proof. intros h k. induction k;[exact zero_block|apply h;assumption]. Qed.
Lemma add_repeat k : Nat.iter k add2 0 = 2*k.
Proof.
 induction k; [reflexivity|].
 change (Nat.iter k add2 0+2 = 2*S k). lia.
Qed.
Lemma third n : Odd 1 n = 2*n+4.
Proof. change (Nat.iter (n+2) add2 0=2*n+4). rewrite add_repeat. lia. Qed.
Lemma pair_repeat k : block (Nat.iter (2*k) (Odd 1) 0).
Proof.
 induction k as [|k IH]; [exact zero_block|].
 replace (2*S k) with (S(S(2*k))) by lia.
 change (block (Odd 1 (Odd 1 (Nat.iter (2*k) (Odd 1) 0)))).
 rewrite !third. destruct IH as [a ha]. exists (4*a+2). lia.
Qed.
Lemma odd_keep i : forall n, block n -> block (Odd (S(S i)) n).
Proof.
 induction i as [|i IH];intros n hn.
 - change (block (Nat.iter (n+2) (Odd 1) 0)).
   destruct hn as [a e]. replace (n+2) with (2*(3*a+1)) by lia. apply pair_repeat.
 - exact (keep_block _ IH (n+2)).
Qed.
Lemma odd_returns i : forall n,block n -> block (down add2 add2 (S i) n).
Proof.
 induction i as [|i IH];intros n hn.
 - change (block (Odd 1 n+2)).
   rewrite third. destruct hn as [a e]. exists (2*a+1). lia.
 - exact (IH _ (odd_keep i n hn)).
Qed.
Lemma zero_returns n : block (diag n).
Proof. exact (odd_returns n 0 zero_block). Qed.
Lemma even_keep i n : block (tower diag i n).
Proof.
 revert n. induction i as [|i IH];intro n;[exact (zero_returns n)|].
 exact (keep_block _ (fun x _=>IH x) (n+2)).
Qed.
Lemma even_returns i : forall n,block n -> block (down diag idle i n).
Proof.
 induction i as [|i IH];intros n hn;[exact hn|exact (IH _ (even_keep (S i) n))].
Qed.
Lemma whole k : block (descent k).
Proof. exact (even_returns k _ zero_block). Qed.
Lemma residue a b : a=6*b -> 2*a+4=3*((2*a+3)/3)+1 /\ 2*a+6=3*((2*a+6)/3).
Proof.
 intro H.
 assert (e: (2*a+3)/3=4*b+1).
 { symmetry. apply Nat.div_unique with (r:=0);lia. }
 assert (g: (2*a+6)/3=4*b+2).
 { symmetry. apply Nat.div_unique with (r:=0);lia. }
 lia.
Qed.
Lemma size13 : 2*seed13+4=3*turns13+1.
Proof.
 destruct (whole 1) as [b e]. exact (proj1 (residue seed13 b e)).
Qed.
Lemma size14 : 2*seed14+6=3*turns14.
Proof.
 destruct (whole 3) as [b e]. exact (proj2 (residue seed14 b e)).
Qed.
Print Assumptions size13.
Print Assumptions size14.
