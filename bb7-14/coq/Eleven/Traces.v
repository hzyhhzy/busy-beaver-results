From Eleven Require Export Return.
From Higher Require Firm.

Definition ok n := exists x, n=6*x+2.
Definition even0 n := exists x, n=2*x.
Definition valid n := n=0 \/ ok n.
Lemma ok2 n : ok n -> even0 n.
Proof. intros [q Hq]; exists (3*q+1);lia. Qed.
Lemma ok3 n : ok n -> phase n.
Proof. intros [q Hq]; exists (4*q+2);lia. Qed.

Lemma first n : chain add2 1 n = 2*n+2.
Proof.
  change (Nat.iter (S n) add2 0=2*n+2).
  induction n; [reflexivity|].
  change (Nat.iter (S n) add2 0+2=2*S n+2). lia.
Qed.
Lemma pairs_odd m : ok (Nat.iter (S (2*m)) (chain add2 1) 0).
Proof.
  induction m as [|m [k Hk]];[exists 0; reflexivity|].
  replace (2*S m) with (S (S (2*m))) by lia.
  change (ok (chain add2 1 (chain add2 1 (Nat.iter (S (2*m)) (chain add2 1) 0)))).
  rewrite !first. exists (4*k+2);lia.
Qed.
Lemma two_up k n : even0 n -> ok (chain add2 (S(S k)) n).
Proof.
  revert n. induction k as [|k IH].
  - intros n [m ->]. exact (pairs_odd m).
  - intros n _. change (ok (Nat.iter (S n) (chain add2 (S(S k))) 0)).
    induction n.
    + apply IH. exists 0;reflexivity.
    + apply IH. apply ok2. exact IHn.
Qed.
Lemma collapse k n : even0 n -> ok (down add2 add2 (S(S k)) n).
Proof.
  revert n. induction k as [|k IH];intros n Hn.
  - change (ok (chain add2 1 (chain add2 2 n)+2)).
    rewrite first. destruct (two_up 0 n Hn) as [x Hx]. exists (2*x+1);lia.
  - apply IH. apply ok2. exact (two_up (S k) n Hn).
Qed.
Lemma ready n : valid n -> ok (diag n).
Proof.
  intros [-> | [k Hk]].
  - exists 0. reflexivity.
  - replace n with (S (S (6*k))) by lia.
    apply collapse. exists 0;reflexivity.
Qed.
Lemma stable : closed valid diag.
Proof. intros x Hx;right;apply ready;assumption. Qed.

Lemma diag_fast : fast 2 diag.
Proof.
  assert (floor:forall k n,n+2*k+2<=down add2 add2 k n).
  { induction k;intros n.
    - change (n+2*0+2<=n+2). lia.
    - specialize (IHk (value add2 k n)).
      pose proof (Firm.lfast _ odd_base_fast (S k) n) as H.
      change (n+2<=value add2 k n) in H. cbn [down]. lia. }
  intro k. specialize (floor k 0). unfold diag. lia.
Qed.
Lemma positive k n : valid n -> ok (chain diag k n).
Proof.
  revert n. induction k as [|k IH];intros n Hn;[apply ready;assumption|].
  change (ok (chain diag k (Nat.iter n (chain diag k) 0))).
  apply IH. exact (multiclosed _ _ (kept valid diag (or_introl eq_refl) stable k)
                                  n 0 (or_introl eq_refl)).
Qed.
Print Assumptions ready.
