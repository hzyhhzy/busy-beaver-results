From Summit Require Export Old.

Lemma raise_ineq i b n u h e q c :
   b <= 2 -> n+2 <= u -> 4*h <= e -> u+1 <= e -> i+1 <= q ->
   c <= 128*q*e ->
   3*n+10*(3*i+b)+43+18*u+c+128*(2*q)*h <= 128*(2*q)*e.
Proof. intros. nia. Qed.
Lemma bill_up b i f p : b <= 2 -> fast 2 f -> bill (budget i) f p ->
   bill (budget (S i)) (fun n => Nat.iter (n+2) f 0) (up (3*i+b) f p).
Proof.
  intros Hb Hf Hprice n. unfold up.
  pose proof (block_bill _ _ _ Hprice (n+2) 0).
  pose proof (iter_fast _ _ (n+2) 0 Hf).
  remember (Nat.iter (n+2) f 0) as u.
  unfold budget in *. rewrite Nat.pow_succ_r'.
  apply raise_ineq; try lia; try apply pow_small.
  replace (4*2^n) with (2^(2+n)) by (rewrite Nat.pow_add_r; reflexivity).
  apply Nat.pow_le_mono_r; lia.
Qed.
Lemma all_triples b f p : b <= 2 -> fast 2 f -> bill (budget 0) f p ->
   forall i, bill (budget i) (tower f i) (costs f p b i).
Proof.
  intros Hb Hf Hprice i. induction i; [exact Hprice|].
  apply bill_up; [assumption|apply tower_fast; assumption|assumption].
Qed.
Lemma pt_bill : bill (budget 0) add2 pt.
Proof.
 intro n. unfold pt,budget,add2. rewrite Nat.pow_add_r.
 change (2^2) with 4. change (2^0) with 1. pose proof (pow_small n). lia.
Qed.
Lemma odd_bill i : bill (budget i) (Odd i) (fee2 i).
Proof. apply all_triples; [lia|exact odd_base_fast|exact pt_bill]. Qed.
Lemma wrap_ineq n m q e p :
  n+1 <= q -> m+1 <= e -> p <= 128*q*e ->
  48*n+78+p+6*m+128*q <= 128*(e*q*4).
Proof. intros. nia. Qed.
Lemma wrap_bill n m p : p <= budget n*2^m ->
   48*n+78+p+6*m+budget 0*2^n <= budget 0*2^(m+n+2).
Proof.
  unfold budget. rewrite !Nat.pow_add_r. change (2^0) with 1. change (2^2) with 4.
  rewrite Nat.mul_1_r. intros Hp. apply wrap_ineq; [apply pow_small|apply pow_small|exact Hp].
Qed.
Lemma zero_bill : bill (budget 0) baseE price1.
Proof.
  intros n. unfold price1,baseE.
  pose proof (odd_bill n 0).
  pose proof (wrap_bill n (Odd n 0) (fee2 n 0) ltac:(lia)). lia.
Qed.
Lemma even_bill i : bill (budget i) (Even i) (fee1 i).
Proof. apply all_triples; [lia|exact even_base_fast|exact zero_bill]. Qed.
Lemma Gbill : bill (budget 0) Gfun price0.
Proof.
  intros s. unfold price0,Gfun.
  pose proof (even_bill s 0).
  pose proof (wrap_bill s (Even s 0) (fee1 s 0) ltac:(lia)). lia.
Qed.

Lemma all_charges i : bill (budget i) (tower Gfun i) (fee0 i).
Proof. apply all_triples;[lia|exact TrawlScale.fast0|exact Gbill]. Qed.
Local Opaque Gfun Fww fee0.
Lemma cost_first : fee0 7 0<=budget 7*2^first.
Proof. pose proof (all_charges 7 0). unfold first. lia. Qed.
Lemma cost_last :
 spent (tower Gfun 6) (fee0 6) (first+2) 0<=budget 6*2^value.
Proof.
 pose proof (block_bill _ _ _ (all_charges 6) (first+2) 0).
 change (spent (tower Gfun 6) (fee0 6) (first+2) 0<=budget 6*2^(Nat.iter (first+2) (tower Gfun 6) 0)).
 lia.
Qed.
Lemma ordered : first+2<=value.
Proof. exact (tower_fast Gfun 7 TrawlScale.fast0 first). Qed.
Lemma length : 14<=first.
Proof. pose proof (tower_start Gfun 7 TrawlScale.fast0). unfold first. lia. Qed.
Local Opaque first.
Lemma total_bill : total<=2^(value+16).
Proof.
 pose proof cost_first. pose proof cost_last.
 pose proof ordered. pose proof (Nat.pow_le_mono_r 2 first value ltac:(lia) ltac:(lia)).
 pose proof (pow_small value).
 unfold budget in *. change (2^7) with 128 in *. change (2^6) with 64 in *.
 unfold total,charge,ut3. fold value.
 replace (value+16) with (8+(8+value)) by lia.
 rewrite !Nat.pow_add_r. change (2^8) with 256. lia.
Qed.
Local Opaque value total.
Lemma time : total<=Fw value.
Proof.
 pose proof length. pose proof ordered.
 eapply Nat.le_trans;[|exact (Fin3_Fw value ltac:(lia))].
 eapply Nat.le_trans;[|exact (Nat.lt_le_incl _ _ (fin3 value ltac:(lia)))].
 eapply Nat.le_trans;[exact total_bill|].
 apply Nat.pow_le_mono_r;lia.
Qed.
Print Assumptions all_charges.
Print Assumptions total_bill.
Print Assumptions time.
