From Flare Require Export Amounts.
From Higher Require Firm.

Lemma larger k n : n<=down add2 add2 k n.
Proof.
  revert n. induction k as [|k IH]; intro n.
  - change (n<=n+2);lia.
  - eapply Nat.le_trans; [|apply IH].
    pose proof (Firm.lfast _ odd_base_fast (S k) n).
    change (n+2<=value add2 k n) in H. lia.
Qed.
Lemma head k n : chain add2 k n <= down add2 add2 k n.
Proof. destruct k; [reflexivity|exact (larger k (value add2 k n))]. Qed.
Lemma seed2 k : chain add2 k 0=2.
Proof.
  induction k; [reflexivity|].
  change (chain add2 k 0=2);exact IHk.
Qed.
Lemma double_start k : chain add2 k 2<=diag (S k).
Proof.
  change (chain add2 k 2<=down add2 add2 k (chain add2 (S k) 0)).
  rewrite seed2. apply head.
Qed.
Lemma plus_dom : dominates 2 add2 S.
Proof. unfold dominates,add2;intros;lia. Qed.
Lemma diagonal x n : x+2<=n -> 2*Fw x+2<=diag n.
Proof.
  destruct n as [|[|k]];intro H;try lia.
  eapply Nat.le_trans;[|apply double_start].
  apply (Firm.diagonal add2 S odd_base_fast succ_fast plus_dom k 2 x);lia.
Qed.
Lemma dom_w : dominates 2 diag Fw.
Proof. intros x n Hn;apply diagonal;lia. Qed.
Lemma ev_dom k : dominates 2 (ev k) (FwN k).
Proof. exact (Firm.ldom diag Fw diag_fast dom_w k). Qed.

(* No numerical expansion of the large inputs is needed. *)
Lemma d0 : diag 0=2. Proof. reflexivity. Qed.
Lemma d2 : diag 2=8. Proof. reflexivity. Qed.
Local Opaque Fin Fw diag.
Definition boost:=Fw 5.
Lemma boost_size : 4096<=boost.
Proof.
  pose proof (fin3 5 ltac:(lia)) as h.
  apply Nat.le_trans with (Fin 3 5).
  - apply Nat.le_trans with (2^(2*5+10)); [|exact (Nat.lt_le_incl _ _ h)].
    change (2^12<=2^(2*5+10)). apply Nat.pow_le_mono_r;lia.
  - unfold boost. apply Fin3_Fw. lia.
Qed.
Lemma seed8 : boost+65<=diag 8.
Proof.
  pose proof (diagonal 5 8 ltac:(lia)).
  pose proof boost_size. unfold boost in *. lia.
Qed.
Local Opaque boost.
Lemma fuel m t : m+65<=t -> 2*Nat.iter m Fw 64+2 <= ev 1 t.
Proof.
  intro H. change (2*Nat.iter m Fw 64 + 2 <= Nat.iter (S t) diag 0).
  replace (S t) with (m+(S t-m)) by lia.
  rewrite iter_cat. apply (iter_dom 2 _ _ dom_w m).
  pose proof (iter_fast diag 2 (S t-m) 0 diag_fast);lia.
Qed.
Lemma low0 f k : chain f k 0=f 0.
Proof. induction k; [reflexivity|exact IHk]. Qed.
Lemma low2 f k : chain f (S k) 2=chain f k (chain f k (f 0)).
Proof.
  change (chain f k (chain f k (chain f k 0))=chain f k (chain f k (f 0))).
  rewrite low0. reflexivity.
Qed.
Lemma low1 f : chain f 1 2=f (f (f 0)).
Proof. reflexivity. Qed.
Lemma lowend (f:nat->nat) : f 0=2 -> f 2=8 ->
  chain f 2 2=chain f 1 (f 8).
Proof.
  intros Hv Hv'. rewrite (low2 f 1). rewrite Hv. rewrite low1. rewrite Hv,Hv'. reflexivity.
Qed.
Lemma seed_ev : ev 2 2=ev 1 (diag 8).
Proof. exact (lowend diag d0 d2). Qed.
Print Assumptions seed8.
