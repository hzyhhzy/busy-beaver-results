From Wiki Require Export Scale.
From Flare Require Export Pair.
From Higher Require Firm.

Definition Jold := FwN 1 (FwN 1 2).
Definition Jnew := FwN 1 (Nat.iter boost Fw 64).
Definition Jwiki := Scale.next (Nat.iter (omega 5) omega 64).
Definition Wtwice := Scale.twice.
Local Opaque diag Fw FwN Fww boost.
Lemma floor_all k n : n<=down diag idle k n.
Proof.
  revert n. induction k as [|k IH]; intro n; [reflexivity|].
  eapply Nat.le_trans; [|apply IH].
  pose proof (Firm.lfast _ diag_fast (S k) n).
  change (n+2<=value diag k n) in H. lia.
Qed.
Lemma floor_one k n : ev (S k) n<=down diag idle (S k) n.
Proof. exact (floor_all k (value diag k n)). Qed.
Lemma diagonal_again k : 2*Fww k+2<=descend (S(S k)).
Proof.
  change (2*Fww k+2<=down diag idle (S k) (chain diag (S(S k)) 0)).
  rewrite low0,d0. eapply Nat.le_trans; [|apply floor_one].
  exact (Firm.diagonal diag Fw diag_fast Fw_fast dom_w k 2 k ltac:(lia) ltac:(lia)).
Qed.
Lemma unpack : middle=ev 1 (ev 2 2).
Proof.
  change (ev 1 (ev 2 (chain diag 3 0))=ev 1 (ev 2 2)).
  rewrite low0,d0. reflexivity.
Qed.

Local Opaque Fw FwN Fww ev diag boost.
Lemma mid_bound : 2*Jnew+2<=middle.
Proof.
  rewrite unpack. apply (ev_dom 1). rewrite seed_ev. apply fuel. exact seed8.
Qed.
Lemma high : Jold<=Jnew.
Proof.
  unfold Jold,Jnew. apply (rise_mono _ Fw_fast Fw_mono 1).
  eapply Nat.le_trans with (m:=Nat.iter 3 Fw 64).
  - change (Nat.iter 3 Fw 2 <= Nat.iter 3 Fw 64). apply iter_mono;[exact Fw_mono|lia].
  - apply (iter_rank _ 1); [exact Fw_fast|]. pose proof boost_size;lia.
Qed.
Lemma keep_one m : 64<=FwN 1 (Nat.iter m Fw 64).
Proof.
  eapply Nat.le_trans with (m:=Nat.iter m Fw 64+1).
  - pose proof (iter_fast Fw 1 m 64 Fw_fast);lia.
  - exact (rise_fast Fw 1 Fw_fast (Nat.iter m Fw 64)).
Qed.
Lemma roomy : 64<=Jnew. Proof. exact (keep_one boost). Qed.
Lemma wiki_lower : Jwiki<=Jnew.
Proof.
  unfold Jwiki,Jnew. apply below_next.
  eapply Nat.le_trans;[apply (below_it _ _ below_omega Fw_mono);apply Nat.le_refl|].
  apply (iter_rank _ 1);[exact Fw_fast|exact (below_omega 5)].
Qed.
Local Opaque Jold Jnew Jwiki middle.
Lemma total_floor : 4*Fww (2*Jnew+1)+9<=credit.
Proof.
  pose proof mid_bound as h.
  assert (e:exists k,middle=S k) by (destruct middle;[lia|eauto]).
  destruct e as [k eq].
  unfold credit,outnum. rewrite eq in *. pose proof (diagonal_again k).
  pose proof (Fww_mono (2*Jnew+1) k ltac:(lia)). lia.
Qed.
Local Transparent Fww FwN.
Lemma extra_level x t : 64<=x -> t<Fww x -> FwN x (64+4*t)<=Fww (x+1).
Proof.
  intros Hx Ht.
  set (g:=FwN x).
  assert (H: t < g (x+1)).
  { eapply Nat.lt_le_trans;[exact Ht|]. apply (rise_mono _ Fw_fast Fw_mono x). lia. }
  assert (B:forall i,2*i+1<=g i) by exact (FwN_big x).
  eapply Nat.le_trans with (m:=Nat.iter 5 g (x+1)).
  - change (g (64+4*t)<=g (g (g (g (g (x+1)))))).
    apply (rise_mono _ Fw_fast Fw_mono x).
    pose proof (B (x+1)). pose proof (B (g (x+1))).
    pose proof (B (g (g (x+1)))). pose proof (B (g (g (g (x+1))))). lia.
  - unfold Fww. rewrite (Nat.add_1_r x) at 2.
    exact (iter_rank _ 1 5 (x+1+1) (x+1) (rise_fast _ x Fw_fast) ltac:(lia)).
Qed.
Print Assumptions diagonal_again.
Print Assumptions total_floor.
Print Assumptions extra_level.
