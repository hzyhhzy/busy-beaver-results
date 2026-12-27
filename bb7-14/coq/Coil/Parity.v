From Loom Require Export Parity.
From Coil Require Export Gates.

(* Only the final addend of the odd descent changes. *)
Lemma shift i n : down add2 add3 i n=S (down add2 add2 i n).
Proof.
 revert n. induction i;intro n;[unfold add3,add2;cbn [down];lia|apply IHi].
Qed.
Lemma plus_one n : diag3 n=S (Steps.diag n).
Proof. exact (shift (S n) 0). Qed.
Definition residue1 n := exists r,n=6*r+1.
Lemma base_mod n : residue1 (diag3 n).
Proof. rewrite plus_one. destruct (zero_returns n) as [r e]. exists r;lia. Qed.
Lemma powered i : forall n,residue1 (tower diag3 i n).
Proof.
 induction i as [|i IH];intro n;[exact (base_mod n)|].
 change (residue1 (Nat.iter (n+2) (tower diag3 i) 0)).
 replace (n+2) with (S(S n)) by lia. apply IH.
Qed.
Lemma end_mod i : forall n,residue1 (down diag3 idle (S i) n).
Proof.
 induction i;intro n;[exact (powered 1 n)|apply IHi].
Qed.
Lemma phase_mod n : residue1 (phase n).
Proof. unfold phase,descend. replace (n+4) with (S(n+3)) by lia. apply end_mod. Qed.
Lemma all_mod i : residue1 (Nat.iter i phase seed).
Proof. destruct i;[exact (end_mod 1 0)|apply phase_mod]. Qed.
Lemma sizes n : residue1 n ->
 2*n+1=4*((n-1)/2)+3 /\ 2*n+6=4*((n+3)/2).
Proof.
 intros [r e].
 assert (a:(n-1)/2=3*r) by (symmetry;apply Nat.div_unique with (r:=0);lia).
 assert (b:(n+3)/2=3*r+2) by (symmetry;apply Nat.div_unique with (r:=0);lia).
 lia.
Qed.
Lemma seed_mod : residue1 seed.
Proof. exact (end_mod 1 0). Qed.
Lemma first_mod : residue1 first.
Proof. exact (all_mod count1). Qed.
Lemma second_mod : residue1 second.
Proof. exact (all_mod count2). Qed.
Local Opaque seed first second.
Lemma size1 : 2*seed+1=4*count1+3.
Proof. exact (proj1 (sizes seed seed_mod)). Qed.
Lemma size2 : 2*first+6=4*count2.
Proof. exact (proj2 (sizes first first_mod)). Qed.
Lemma size3 : 2*second+1=4*count3+3.
Proof. exact (proj1 (sizes second second_mod)). Qed.
Print Assumptions phase_mod.
Print Assumptions size3.
