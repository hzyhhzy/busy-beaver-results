From Beyond Require Export Tables.
Definition yk p k := yy p (2*k+2).
Definition V1 := FwN 1.
Definition V2 := FwN 2.
Definition V3 := FwN 3.
Section Shared.
Variable flag:bool.
Local Notation device := (wide flag).

Lemma h10 l r : runs device (delay flag) (CL (c0 (c1 l)) H r) (CL l H (c0 (c1 r))).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma h00 l r : runs device 2 (CL (c0 (c0 l)) H r) (CR (c1 l) A (c1 r)).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma h1 l r : runs device 1 (CL (c1 l) H r) (CL l H (c1 r)).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma a1 l r : runs device 1 (CR l A (c1 r)) (CR (c1 l) A r).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma a011 l r : runs device 5 (CR l A (c0 (c1 (c1 r)))) (CL l H (c1 (c0 (c1 r)))).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma a010 l r : runs device 3 (CR l A (c0 (c1 (c0 r)))) (CL (c1 (c1 l)) D (c0 r)).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma d1 l r : runs device 1 (CL (c1 l) D r) (CL l D (c1 r)).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma d011 l r : runs device 3 (CL (c0 l) D (c1 (c1 r))) (CR (c0 (c1 (c0 l))) A r).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma a00 l r : runs device 2 (CR l A (c0 (c0 r))) (CR (c1 (c1 l)) I r).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma i11 l r : runs device 2 (CL (c1 (c1 l)) I r) (CL l I (c1 (c0 r))).
Proof. destruct flag,l,r; reflexivity. Qed.
Lemma i01 l r : runs device (delay flag) (CL (c1 (c0 l)) I r) (CL l H (c1 (c0 r))).
Proof. destruct flag,l,r; reflexivity. Qed.

Lemma rightA u l r : runs device u (CR l A (ones u r)) (CR (ones u l) A r).
Proof.
  revert l. induction u; intros l; [reflexivity|].
  via (a1 l (ones u r)). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma leftH u l r : runs device u (CL (ones u l) H r) (CL l H (ones u r)).
Proof.
  revert r. induction u; intros r; [reflexivity|].
  via (h1 (ones u l) r). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma leftD u l r : runs device u (CL (ones u l) D r) (CL l D (ones u r)).
Proof.
  revert r. induction u; intros r; [reflexivity|].
  via (d1 (ones u l) r). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma cc_pair p a z : runs device (2*a+8) (cc p a (pairs 1 z)) (cc (S p) a z).
Proof.
  unfold cc. via (a010 (ones a (blocks p)) z).
  via (leftD (S (S a)) (blocks p) (c0 z)).
  cbn [ones]. rewrite <- (blocks0 p) at 1. via (d011 _ _).
  rewrite (blocks0 p). last (rightA a (blocks (S p)) (c0 z)). all:lia.
Qed.
Lemma cc_grow p a k z :
  runs device (k*(2*a+8)) (cc p a (pairs k z)) (cc (p+k) a z).
Proof.
  revert p. induction k as [|k IH]; intros p.
  - rewrite Nat.add_0_r. reflexivity.
  - via (cc_pair p a (pairs k z)). replace (p+S k) with (S p+k) by lia.
    last (IH (S p)). all:nia.
Qed.
Lemma cc_to_y p a k z :
  runs device (k*(2*a+8)+2) (cc p a (pairs k (c0 z))) (yy (p+k) (a+2) z).
Proof.
  via (cc_grow p a k (c0 z)). replace (a+2) with (S (S a)) by lia.
  last (a00 (ones a (blocks (p+k))) z).
Qed.
Lemma cc_to_x p a z :
  runs device (5+a) (cc p a (c1 (c1 z))) (xx p (S a) (c1 z)).
Proof.
  via (a011 (ones a (blocks p)) z).
  unfold xx. cbn [ones]. rewrite <- c1_comm. last (leftH a (blocks p) _).
Qed.

Lemma x0 a z : runs device (a+3) (xx 0 a z) (cc 0 (value 0 a) z).
Proof.
  rewrite value_0. via (h00 nil (ones a (c0 z))).
  unfold cc. replace (S (S a)) with (S a+1) by lia.
  rewrite <- ones_cat. last (rightA (S a) (c1 nil) (c0 z)). all:lia.
Qed.
Lemma xS p a z : runs device (delay flag) (xx (S p) a z) (xx p 0 (ones a (pairs 1 z))).
Proof.
  unfold xx. cbn [ones pairs]. rewrite c1_comm. apply h10.
Qed.
Lemma linear p k x y : runs device k x y ->
  (forall b, 4*score x+64<=b -> 4*k<=300*(b+1)*(b+1)) ->
  fees device (price p) 1 x y.
Proof.
  intros Hk slim. apply fees_one.
  exact (up_level device S 3 (p+3) x y succ_fast (pay_scan _ _ _ _ Hk slim) ltac:(lia)).
Qed.
Definition complete p :=
  forall a z, fees device (price p) 1 (xx p a z) (cc p (value p a) z).
Lemma cloop p : complete p -> forall m u z,
  fees device (price p) (2*m)
    (cc p u (ones m (pairs 1 z)))
    (cc p (Nat.iter m (W p) u) (pairs 1 z)).
Proof.
  intros IH m. induction m as [|m more]; intros u z.
  - apply fees_nil.
  - change (ones (S m) (pairs 1 z)) with (c1 (ones m (c1 (c0 z)))).
    rewrite c1_comm.
    assert (Hc: fees device (price p) 1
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
  assert (hs:fees device (price p) 1 (xx (S p) a z) (xx p 0 (ones a (pairs 1 z)))).
  { eapply linear; [apply xS|pose proof (delay_bound flag); intros; nia]. }
  thenfee hs. thenfee (IH 0 (ones a (pairs 1 z))). thenfee (cloop p IH a 2 z).
  eapply linear; [apply cc_pair|rewrite score_c; intros; nia].
Qed.
Theorem complete_all p : complete p.
Proof.
  induction p; [|exact (complete_step p IHp)].
  intros a z. eapply linear; [apply x0|]. rewrite score_x. intros; nia.
Qed.
Lemma call p b z : fees device Fw 1 (xx p (S b) z) (cc p (W p b) z).
Proof.
  apply (fin_diag device (p+3)); [exact (complete_all p (S b) z)|].
  rewrite score_x. intros; lia.
Qed.
Lemma grow p a k z :
  fees device Fw 1 (cc p a (pairs k (c0 z))) (yy (p+k) (a+2) z).
Proof.
  apply scan_fw. eapply pay_scan; [apply cc_to_y|].
  rewrite score_c, score_pairs. intros; nia.
Qed.
Lemma call_grow p b k z :
  fees device Fw 2 (xx p (S b) (pairs k (c0 z))) (yy (p+k) (W p b+2) z).
Proof. thenfee (call p b _). endfee (grow p _ k z). Qed.
Lemma leftI k l r : runs device (2*k) (CL (ones (2*k) l) I r) (CL l I (pairs k r)).
Proof.
  revert r. induction k as [|k IH]; intros r; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  via (i11 (ones (2*k) l) r). cbn [pairs]. rewrite <- add_pair.
  last (IH _). all:lia.
Qed.
Lemma eat p k z : runs device (2*k+3+delay flag)
   (yy (S p) (2*k+2) (c1 z)) (xx p 2 (pairs (S k) z)).
Proof.
  unfold yy. replace (2*k+2) with (2*S k) by lia.
  change (CR (ones (2*S k) (blocks (S p))) I (c1 z))
    with (CL (c1 (ones (2*S k) (blocks (S p)))) I z).
  rewrite <- c1_comm. via (leftI (S k) (c1 (blocks (S p))) z).
  via (i01 (c1 (blocks p)) _).
  last (h1 (blocks p) (c1 (c0 (pairs (S k) z)))). all:lia.
Qed.
Local Opaque W.
Lemma launch p k j z : W p 1 = 2*k ->
  fees device Fw 2 (xx p 2 (pairs j (c0 z))) (yk (p+j) k z).
Proof.
  intros E. unfold yk. rewrite <- E. apply call_grow.
Qed.
Lemma one_mark p k k' t : W p 1 = 2*k' ->
  fees device Fw 3 (yk (S p) k (pairs 1 t)) (yk (S p+k) k' t).
Proof.
  intro E. assert (pre: fees device Fw 1 (yk (S p) k (pairs 1 t))
                                  (xx p 2 (pairs (S k) (c0 t)))).
  { apply scan_fw. eapply pay_scan; [exact (eat p k (c0 t))|].
    unfold yk. rewrite score_y. pose proof (delay_bound flag). intros; nia. }
  thenfee pre. replace (S p+k) with (p+S k) by lia. apply launch. assumption.
Qed.

Lemma cscan p u j t : fees device Fw 1
    (cc p u (pairs j t)) (cc (p+j) u t).
Proof.
  apply scan_fw. eapply pay_scan; [apply cc_grow|].
  rewrite score_c,score_pairs. intros; nia.
Qed.
Lemma edge p u t : fees device Fw 2
    (cc p u (c1 (c1 t))) (cc p (W p u) (c1 t)).
Proof.
  assert (Hc:fees device Fw 1 (cc p u (c1 (c1 t))) (xx p (S u) (c1 t))).
  { apply scan_fw. eapply pay_scan; [apply cc_to_x|]. rewrite score_c; intros; nia. }
  thenfee Hc. endfee (call _ _ _).
Qed.
Lemma last_mark p k z : fees device Fw 3
    (yk (S p) k (c1 z)) (cc (S p+k) (W p 1) z).
Proof.
  assert (Hc:fees device Fw 1 (yk (S p) k (c1 z)) (xx p 2 (pairs (S k) z))).
  { apply scan_fw. eapply pay_scan; [apply eat|]. unfold yk; rewrite score_y.
    pose proof (delay_bound flag); intros; nia. }
  thenfee Hc. thenfee (call p 1 _). replace (S p+k) with (p+S k) by lia.
  endfee (cscan p _ (S k) z).
Qed.
End Shared.
Print Assumptions call_grow.
Print Assumptions one_mark.
Print Assumptions last_mark.
