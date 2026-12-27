From Twelve Require Export Old.

(* xx uses a = b+1 for the length of the string of ones.  In particular
   a=0 represents b=-1, an internal call with result 2. *)
Fixpoint W p b :=
  match p with 0 => b+3 | S j => Nat.iter (b+1) (W j) 2 end.
Definition value p a := match a with 0 => 2 | S b => W p b end.
Lemma value_s p a : value (S p) a = Nat.iter a (W p) 2.
Proof. destruct a; [reflexivity|]. cbn [value W]. rewrite Nat.add_1_r. reflexivity. Qed.
Lemma value_0 a : value 0 a = S (S a).
Proof. destruct a; [reflexivity|]. cbn [value W]. lia. Qed.
Lemma x0 a z : runs old (a+3) (xx 0 a z) (cc 0 (value 0 a) z).
Proof.
  rewrite value_0. via (h00 nil (ones a (c0 z))).
  unfold cc. replace (S (S a)) with (S a+1) by lia.
  rewrite <- ones_cat. last (rightA (S a) (c1 nil) (c0 z)). all:lia.
Qed.
Lemma xS p a z : runs old 2 (xx (S p) a z) (xx p 0 (ones a (pairs 1 z))).
Proof.
  unfold xx. cbn [ones pairs]. rewrite c1_comm. apply h10.
Qed.
Definition price p := Fin (p+3).
Lemma linear p k x y : runs old k x y ->
  (forall b, 4*score x+64<=b -> 4*k<=300*(b+1)*(b+1)) ->
  fees old (price p) 1 x y.
Proof.
  intros Hk slim. apply fees_one.
  exact (up_level old S 3 (p+3) x y succ_fast (pay_scan _ _ _ _ Hk slim) ltac:(lia)).
Qed.
Definition complete p :=
  forall a z, fees old (price p) 1 (xx p a z) (cc p (value p a) z).
Lemma cloop p : complete p -> forall m u z,
  fees old (price p) (2*m)
    (cc p u (ones m (pairs 1 z)))
    (cc p (Nat.iter m (W p) u) (pairs 1 z)).
Proof.
  intros IH m. induction m as [|m more]; intros u z.
  - apply fees_nil.
  - change (ones (S m) (pairs 1 z)) with (c1 (ones m (c1 (c0 z)))).
    rewrite c1_comm.
    assert (Hc: fees old (price p) 1
      (cc p u (c1 (c1 (ones m (c0 z))))) (xx p (S u) (c1 (ones m (c0 z))))).
    { eapply linear; [apply cc_to_x|]. rewrite score_c. intros; nia. }
    thenfee Hc. rewrite <- (c1_comm m (c0 z)).
    thenfee (IH (S u) (ones m (pairs 1 z))).
    cbn [value]. change (Nat.iter (S m) (W p) u) with (W p (Nat.iter m (W p) u)).
    rewrite <- iter_shift. endfee (more (W p u) z). all:fold Nat.add; lia.
Qed.

Lemma complete_step p : complete p -> complete (S p).
Proof.
  intros IH a z. rewrite value_s. apply fees_one.
  unfold price,Fin. replace (S p+3) with (S (p+3)) by lia.
  eapply raise_one with (n:=1+(1+(2*a+1))); [exact succ_fast| |rewrite score_x; intros; lia].
  assert (hs:fees old (price p) 1 (xx (S p) a z) (xx p 0 (ones a (pairs 1 z)))).
  { eapply linear; [apply xS|intros; nia]. }
  thenfee hs. thenfee (IH 0 (ones a (pairs 1 z))). thenfee (cloop p IH a 2 z).
  eapply linear; [apply cc_pair|rewrite score_c; intros; nia].
Qed.
Theorem complete_all p : complete p.
Proof.
  induction p; [|exact (complete_step p IHp)].
  intros a z. eapply linear; [apply x0|]. rewrite score_x. intros; nia.
Qed.
Lemma call p b z : fees old Fw 1 (xx p (S b) z) (cc p (W p b) z).
Proof.
  apply (fin_diag old (p+3)); [exact (complete_all p (S b) z)|].
  rewrite score_x. intros; lia.
Qed.
Lemma grow p a k z :
  fees old Fw 1 (cc p a (pairs k (c0 z))) (yy (p+k) (a+2) z).
Proof.
  apply scan_fw. eapply pay_scan; [apply cc_to_y|].
  rewrite score_c, score_pairs. intros; nia.
Qed.
Lemma call_grow p b k z :
  fees old Fw 2 (xx p (S b) (pairs k (c0 z))) (yy (p+k) (W p b+2) z).
Proof. thenfee (call p b _). endfee (grow p _ k z). Qed.
Print Assumptions complete_all.
Print Assumptions call_grow.
