From Eleven Require Export Old.

Definition row p b z := entry (2*p+1) (4*b+5) z.
Lemma score_bank p z : score (bank p z) = p+2+count z.
Proof. unfold bank. rewrite scoreL,score_blocks,score_pairs. lia. Qed.
Lemma score_entry p b z : score (entry p b z)=p+b+count z.
Proof. unfold entry. rewrite score_y,count0. reflexivity. Qed.
Lemma score_row p b z : score (row p b z)=(2*p+1)+(4*b+5)+count z.
Proof. apply score_entry. Qed.

Lemma bank_fee p z : fees c4 Fw 1 (bank p z) (phase0 1 3 (2*p+1) z).
Proof.
  apply scan_fw. eapply pay_scan; [apply transfer|].
  rewrite score_bank; intros; nia.
Qed.
Lemma stock_fee p m z : fees c4 Fw 1
    (entry p (2*m+1) (pairs 2 z)) (bank p (pairs m (c0 (c0 z)))).
Proof.
  apply scan_fw. eapply pay_scan; [apply stock_step|].
  rewrite score_entry; intros; nia.
Qed.
Lemma fresh_fee p m : fees c4 Fw 1
    (yy p (2*m+4) nil) (bank p (pairs m (c1 (c1 nil)))).
Proof.
  apply scan_fw. eapply pay_scan; [apply fresh|].
  rewrite score_y; intros; nia.
Qed.
Lemma second_fee p m : fees c4 Fw 1
    (entry p (2*m+1) (c1 (c1 nil)))
    (bank p (pairs (S m) (c0 (c1 nil)))).
Proof.
  apply scan_fw. eapply pay_scan; [apply second|].
  rewrite score_entry; intros; nia.
Qed.
Lemma third_fee p m : fees c4 Fw 1
    (yy p (2*m+5) (c1 nil)) (bank p (pairs (S m) nil)).
Proof.
  apply scan_fw. eapply pay_scan; [apply third|].
  rewrite score_y; intros; nia.
Qed.
Definition done p u := CR (ones (u+4) (blocks p)) Z nil.
Lemma terminal_fee p u : fees c4 Fw 1 (entry p u (pairs 1 nil)) (done p u).
Proof.
  apply scan_fw. eapply pay_scan; [apply terminal|]. intros; nia.
Qed.
Lemma initial_fee : fees c4 Fw 1 (blank J) (xx 2 4 (c1 nil)).
Proof.
  apply scan_fw. eapply pay_scan; [apply begin_old|]. intros; nia.
Qed.

Lemma climb_odd p m z : exists x y, fees c4 Fw (1+7*p+7)
     (bank (2*p+1) (pairs m (c0 z))) (yy (2*x+1+m) (4*y+5) z).
Proof.
  destruct (repeated p 0 0 3 (pairs m (c0 z))) as [a [b Lp]].
  destruct (last3 a b m z) as [x [y Lt]]. exists x,y.
  thenfee (bank_fee _ _).
  replace (2*(2*p+1)+1) with (4*p+3) by lia.
  thenfee Lp. endfee Lt. all:lia.
Qed.
Lemma climb_even p z : exists x y, fees c4 Fw (1+7*p)
    (bank (2*p) z) (row x y z).
Proof.
  destruct (repeated p 0 0 1 z) as [x [y Lt]]. exists x,y.
  thenfee (bank_fee _ _).
  replace (2*(2*p)+1) with (4*p+1) by lia.
  unfold line0,phase0 in Lt. unfold row,entry.
  replace (4*y+5) with (4*y+3+2) by lia. endfee Lt.
Qed.
Print Assumptions climb_odd.
Print Assumptions climb_even.
