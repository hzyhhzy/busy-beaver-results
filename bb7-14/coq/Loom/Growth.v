From Twelve Require Export Locate.
From Wiki Require Export Scale.
From Loom Require Export Parity.

Lemma spent_down f g : fast 2 f -> (forall n,n<=g n) ->
   forall k n, n<=down f g k n.
Proof.
  intros Hf Hg k. induction k as [|k IH]; [exact Hg|].
  intro n. change (n<=down f g k (tower f (S k) n)).
  eapply Nat.le_trans; [|apply IH].
  pose proof (tower_fast _ (S k) Hf n); lia.
Qed.
Lemma first_step f g : fast 2 f -> (forall n,n<=g n) ->
   forall k n,tower f (S k) n<=down f g (S k) n.
Proof.
  intros Hf Hg k n.
  exact (spent_down f g Hf Hg k (tower f (S k) n)).
Qed.
Lemma odd_lower n : Odd (S n) 0<=Steps.diag n.
Proof.
  exact (first_step _ add2 odd_base_fast (fun x=>Nat.le_add_r _ _) n 0).
Qed.
Lemma strong : fast 2 Steps.diag.
Proof.
  intros n. eapply Nat.le_trans;[|apply odd_lower].
  pose proof (odd_start (S n)); lia.
Qed.
Lemma dom : dominates 0 Steps.diag Fw.
Proof.
  intros x n hn. rewrite !Nat.add_0_r in *.
  eapply Nat.le_trans;[|apply odd_lower]. apply odd_diag. lia.
Qed.
Lemma seed : Steps.diag 0=6.
Proof. reflexivity. Qed.
Lemma first_value : seed13=Steps.diag 6.
Proof.
  change (Steps.diag (Steps.diag 0)=Steps.diag 6). rewrite seed. reflexivity.
Qed.
Local Opaque Fw Fww Steps.diag Odd.
Lemma first_bound : 2*Fw 6<=seed13.
Proof.
  rewrite first_value. eapply Nat.le_trans; [|apply odd_lower]. apply odd_diag. lia.
Qed.

Lemma step_double n : 2*n+4<=diag n.
Proof.
 eapply Nat.le_trans;[|apply odd_lower]. pose proof (odd_start (S n));lia.
Qed.
Lemma turn_large n x : x<=n+2 -> 2*Fww x<=turn n.
Proof.
 intro hx. unfold turn,descent.
 replace (n+3) with (S(S(S n))) by lia.
 eapply Nat.le_trans;[|exact (first_step _ idle strong (fun j=>Nat.le_refl _) (S(S n)) 0)].
 exact (tower_diag _ _ strong Fw_fast dom x (S(S(S n))) 0 ltac:(lia)).
Qed.
Lemma grow x : x+2<=turn x.
Proof. pose proof (turn_large x x ltac:(lia)). pose proof (FwN_big x x). change (2*x+1<=Fww x) in H0. lia. Qed.
Lemma seed_expand : seed14=tower diag 1 (tower diag 2 (tower diag 3 0)).
Proof. reflexivity. Qed.
Lemma seed_for x : x<=tower diag 2 (tower diag 3 0) -> Nat.iter x diag seed13<=seed14.
Proof.
 intro H. rewrite seed_expand.
 change (Nat.iter x diag seed13<=Nat.iter (tower diag 2 (tower diag 3 0)+2) diag 0).
 rewrite iter_cat. change (Nat.iter x diag seed13<=Nat.iter (tower diag 2 (tower diag 3 0)) diag seed13).
 exact (iter_rank _ _ _ _ _ strong H).
Qed.
Lemma levels_up : 10<=tower diag 2 (tower diag 3 0).
Proof.
 pose proof (tower_start diag 3 strong).
 pose proof (tower_fast _ 2 strong (tower diag 3 0)). lia.
Qed.
Local Opaque seed13 seed14.
Lemma ratio : 64*seed13+200<=seed14.
Proof.
 pose proof (seed_for 6 ltac:(pose proof levels_up;lia)).

 assert (aux:forall j n,2^j*(n+4)<=Nat.iter j diag n+4).
 { intros j n. induction j.
   - change (1*(n+4)<=n+4). lia.
   - rewrite Nat.pow_succ_r'. pose proof (step_double (Nat.iter j diag n)).
     change (2*2^j*(n+4)<=diag (Nat.iter j diag n)+4). nia. }
 pose proof (aux 6 seed13) as q. change (64*(seed13+4)<=Nat.iter 6 diag seed13+4) in q. lia.
Qed.
Lemma many_seeds : 2*Fw (Fw 6)<=seed14.
Proof.
 pose proof (seed_for 1 ltac:(pose proof levels_up;lia)) as e.
 change (diag seed13<=seed14) in e.
 pose proof first_bound. pose proof (dom (Fw 6) seed13 ltac:(lia)). lia.
Qed.
Lemma finite_big : 2^22 <= Fw 6.
Proof.
 eapply Nat.le_trans;[|apply Fin3_Fw; lia].
 eapply Nat.le_trans;[|exact (Nat.lt_le_incl _ _ (fin3 6 ltac:(lia)))].
 change (2^22<=2^22). apply Nat.le_refl.
Qed.
Lemma enough : 1024<=Fw 6.
Proof.
 eapply Nat.le_trans;[|exact finite_big]. change (2^10<=2^22). apply Nat.pow_le_mono_r;lia.
Qed.
Print Assumptions ratio.
Print Assumptions turn_large.
Print Assumptions finite_big.
