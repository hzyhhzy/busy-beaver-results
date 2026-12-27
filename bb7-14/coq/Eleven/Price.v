From Eleven Require Export Tables.
(* C4 uses the same two inner sweep directions as P12, and has its own stock converter. *)
(* Both sides are stored nearest cell first. Seen from the left, the
   counter is (10)^p. The empty counter has an implicit leading zero. *)
Fixpoint blocks p := match p with 0 => nil | S k => c0 (c1 (blocks k)) end.
Fixpoint pairs p z := match p with 0 => z | S k => c1 (c0 (pairs k z)) end.
Definition xx p a z := CL (blocks p) H (ones a (c0 z)).
Definition cc p a z := CR (ones a (blocks p)) A (c0 z).
Definition yy p a z := CR (ones a (blocks p)) I z.
Lemma blocks0 p : c0 (pop (blocks p)) = blocks p.
Proof. destruct p; reflexivity. Qed.
Lemma add_pair k z : pairs k (c1 (c0 z)) = c1 (c0 (pairs k z)).
Proof. induction k; cbn [pairs]; congruence. Qed.
Lemma pairs_plus k h z : pairs k (pairs h z) = pairs (k+h) z.
Proof. induction k; cbn [pairs Nat.add]; congruence. Qed.
Lemma score_blocks p : count (blocks p)=p.
Proof. induction p; cbn [blocks]; [reflexivity|rewrite count0; cbn [count]; congruence]. Qed.
Lemma score_pairs p z : count (pairs p z)=p+count z.
Proof. induction p; cbn [pairs count Nat.add]; [reflexivity|rewrite count0; congruence]. Qed.
Lemma score_x p a z : score (xx p a z) = p+a+count z.
Proof. unfold xx. rewrite scoreL,count_ones,score_blocks,count0. lia. Qed.
Lemma score_c p a z : score (cc p a z) = p+a+count z.
Proof. unfold cc. rewrite scoreR,count_ones,score_blocks,count0. lia. Qed.
Lemma score_y p a z : score (yy p a z) = p+a+count z.
Proof. unfold yy. rewrite scoreR,count_ones,score_blocks. lia. Qed.

Lemma h10 l r : runs c4 2 (CL (c0 (c1 l)) H r) (CL l H (c0 (c1 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma h00 l r : runs c4 2 (CL (c0 (c0 l)) H r) (CR (c1 l) A (c1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma h1 l r : runs c4 1 (CL (c1 l) H r) (CL l H (c1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma a1 l r : runs c4 1 (CR l A (c1 r)) (CR (c1 l) A r).
Proof. destruct l,r; reflexivity. Qed.
Lemma a011 l r : runs c4 5 (CR l A (c0 (c1 (c1 r)))) (CL l H (c1 (c0 (c1 r)))).
Proof. destruct l,r; reflexivity. Qed.
Lemma a010 l r : runs c4 3 (CR l A (c0 (c1 (c0 r)))) (CL (c1 (c1 l)) D (c0 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma d1 l r : runs c4 1 (CL (c1 l) D r) (CL l D (c1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma d011 l r : runs c4 3 (CL (c0 l) D (c1 (c1 r))) (CR (c0 (c1 (c0 l))) A r).
Proof. destruct l,r; reflexivity. Qed.
Lemma a00 l r : runs c4 2 (CR l A (c0 (c0 r))) (CR (c1 (c1 l)) I r).
Proof. destruct l,r; reflexivity. Qed.
Lemma i11 l r : runs c4 2 (CL (c1 (c1 l)) I r) (CL l I (c1 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma i01 l r : runs c4 2 (CL (c1 (c0 l)) I r) (CL l H (c1 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.

Lemma rightA u l r : runs c4 u (CR l A (ones u r)) (CR (ones u l) A r).
Proof.
  revert l. induction u; intros l; [reflexivity|].
  via (a1 l (ones u r)). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma leftH u l r : runs c4 u (CL (ones u l) H r) (CL l H (ones u r)).
Proof.
  revert r. induction u; intros r; [reflexivity|].
  via (h1 (ones u l) r). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma leftD u l r : runs c4 u (CL (ones u l) D r) (CL l D (ones u r)).
Proof.
  revert r. induction u; intros r; [reflexivity|].
  via (d1 (ones u l) r). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma cc_pair p a z : runs c4 (2*a+8) (cc p a (pairs 1 z)) (cc (S p) a z).
Proof.
  unfold cc. via (a010 (ones a (blocks p)) z).
  via (leftD (S (S a)) (blocks p) (c0 z)).
  cbn [ones]. rewrite <- (blocks0 p) at 1. via (d011 _ _).
  rewrite (blocks0 p). last (rightA a (blocks (S p)) (c0 z)). all:lia.
Qed.
Lemma cc_grow p a k z :
  runs c4 (k*(2*a+8)) (cc p a (pairs k z)) (cc (p+k) a z).
Proof.
  revert p. induction k as [|k IH]; intros p.
  - rewrite Nat.add_0_r. reflexivity.
  - via (cc_pair p a (pairs k z)). replace (p+S k) with (S p+k) by lia.
    last (IH (S p)). all:nia.
Qed.
Lemma cc_to_y p a k z :
  runs c4 (k*(2*a+8)+2) (cc p a (pairs k (c0 z))) (yy (p+k) (a+2) z).
Proof.
  via (cc_grow p a k (c0 z)). replace (a+2) with (S (S a)) by lia.
  last (a00 (ones a (blocks (p+k))) z).
Qed.
Lemma cc_to_x p a z :
  runs c4 (5+a) (cc p a (c1 (c1 z))) (xx p (S a) (c1 z)).
Proof.
  via (a011 (ones a (blocks p)) z).
  unfold xx. cbn [ones]. rewrite <- c1_comm. last (leftH a (blocks p) _).
Qed.

(* xx uses a = b+1 for the length of the string of ones.  In particular
   a=0 represents b=-1, an internal call with result 2. *)
Fixpoint W p b :=
  match p with 0 => b+3 | S j => Nat.iter (b+1) (W j) 2 end.
Definition value p a := match a with 0 => 2 | S b => W p b end.
Lemma value_s p a : value (S p) a = Nat.iter a (W p) 2.
Proof. destruct a; [reflexivity|]. cbn [value W]. rewrite Nat.add_1_r. reflexivity. Qed.
Lemma value_0 a : value 0 a = S (S a).
Proof. destruct a; [reflexivity|]. cbn [value W]. lia. Qed.
Lemma x0 a z : runs c4 (a+3) (xx 0 a z) (cc 0 (value 0 a) z).
Proof.
  rewrite value_0. via (h00 nil (ones a (c0 z))).
  unfold cc. replace (S (S a)) with (S a+1) by lia.
  rewrite <- ones_cat. last (rightA (S a) (c1 nil) (c0 z)). all:lia.
Qed.
Lemma xS p a z : runs c4 2 (xx (S p) a z) (xx p 0 (ones a (pairs 1 z))).
Proof.
  unfold xx. cbn [ones pairs]. rewrite c1_comm. apply h10.
Qed.
Definition price p := Fin (p+3).
Lemma linear p k x y : runs c4 k x y ->
  (forall b, 4*score x+64<=b -> 4*k<=300*(b+1)*(b+1)) ->
  fees c4 (price p) 1 x y.
Proof.
  intros Hk slim. apply fees_one.
  exact (up_level c4 S 3 (p+3) x y succ_fast (pay_scan _ _ _ _ Hk slim) ltac:(lia)).
Qed.
Definition complete p :=
  forall a z, fees c4 (price p) 1 (xx p a z) (cc p (value p a) z).
Lemma cloop p : complete p -> forall m u z,
  fees c4 (price p) (2*m)
    (cc p u (ones m (pairs 1 z)))
    (cc p (Nat.iter m (W p) u) (pairs 1 z)).
Proof.
  intros IH m. induction m as [|m more]; intros u z.
  - apply fees_nil.
  - change (ones (S m) (pairs 1 z)) with (c1 (ones m (c1 (c0 z)))).
    rewrite c1_comm.
    assert (Hc: fees c4 (price p) 1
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
  assert (hs:fees c4 (price p) 1 (xx (S p) a z) (xx p 0 (ones a (pairs 1 z)))).
  { eapply linear; [apply xS|intros; nia]. }
  thenfee hs. thenfee (IH 0 (ones a (pairs 1 z))). thenfee (cloop p IH a 2 z).
  eapply linear; [apply cc_pair|rewrite score_c; intros; nia].
Qed.
Theorem complete_all p : complete p.
Proof.
  induction p; [|exact (complete_step p IHp)].
  intros a z. eapply linear; [apply x0|]. rewrite score_x. intros; nia.
Qed.
Lemma call p b z : fees c4 Fw 1 (xx p (S b) z) (cc p (W p b) z).
Proof.
  apply (fin_diag c4 (p+3)); [exact (complete_all p (S b) z)|].
  rewrite score_x. intros; lia.
Qed.
Lemma grow p a k z :
  fees c4 Fw 1 (cc p a (pairs k (c0 z))) (yy (p+k) (a+2) z).
Proof.
  apply scan_fw. eapply pay_scan; [apply cc_to_y|].
  rewrite score_c, score_pairs. intros; nia.
Qed.
Lemma call_grow p b k z :
  fees c4 Fw 2 (xx p (S b) (pairs k (c0 z))) (yy (p+k) (W p b+2) z).
Proof. thenfee (call p b _). endfee (grow p _ k z). Qed.
Print Assumptions complete_all.
Print Assumptions call_grow.

Lemma leftI k l r : runs c4 (2*k) (CL (ones (2*k) l) I r) (CL l I (pairs k r)).
Proof.
  revert r. induction k as [|k IH]; intros r; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  via (i11 (ones (2*k) l) r). cbn [pairs]. rewrite <- add_pair.
  last (IH _). all:lia.
Qed.

Lemma cscan p u j t : fees c4 Fw 1
    (cc p u (pairs j t)) (cc (p+j) u t).
Proof.
  apply scan_fw. eapply pay_scan; [apply cc_grow|].
  rewrite score_c,score_pairs. intros; nia.
Qed.
Lemma edge p u t : fees c4 Fw 2
    (cc p u (c1 (c1 t))) (cc p (W p u) (c1 t)).
Proof.
  assert (Hc:fees c4 Fw 1 (cc p u (c1 (c1 t))) (xx p (S u) (c1 t))).
  { apply scan_fw. eapply pay_scan; [apply cc_to_x|]. rewrite score_c; intros; nia. }
  thenfee Hc. endfee (call _ _ _).
Qed.
