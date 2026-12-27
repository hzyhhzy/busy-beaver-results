From Flare Require Export Return.
From Higher Require Firm.
Definition ev k := chain diag k.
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
Print Assumptions diag_fast.
