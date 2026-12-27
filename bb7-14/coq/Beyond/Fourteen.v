From Beyond Require Export Walk.
Local Opaque W.
(* In Delay14 the positive-layer H0 G1 takes four steps. Both finite
   connections below include that delay, with no simulation shortcut. *)
Definition finish3 t := ones 3 t.
Definition head14 z := xx 4 2 (pairs 3 (c0 (c0 (finish3 z)))).
Definition crop a t := pairs a (finish3 t).
Lemma boot14 : runs code14 324 (blank Nn) (head14 (crop 3 nil)).
Proof. reflexivity. Qed.
Lemma link14 z : runs code14 260 (CL nil E (zeros 4 z)) (head14 z).
Proof. destruct z; reflexivity. Qed.
Lemma i01f l r : runs code14 3 (CR l I (c0 (c1 r))) (CL l H (pairs 1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma i001 l r : runs code14 3 (CR l I (c0 (c0 (c1 r)))) (CR (ones 3 l) Tape.Z r).
Proof. destruct l,r; reflexivity. Qed.
Lemma i0000 l r : runs code14 5 (CR l I (zeros 4 r)) (CL (ones 2 l) K (ones 2 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma k11 l r : runs code14 4 (CL (c1 (c1 l)) K r) (CL l K (c0 (c1 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma k0h l r : runs code14 2 (CL (c0 (c1 l)) K r) (CL l H (pairs 1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma k1e l r : runs code14 1 (CL (c1 l) K r) (CL l E (c0 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma e10 l r : runs code14 2 (CL (c0 (c1 l)) E r) (CL l E (c0 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma kflip k l r : runs code14 (4*k)
  (CL (ones (2*k) l) K (c0 r)) (CL l K (c0 (pairs k r))).
Proof.
  revert r. induction k as [|k IH]; intros r; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  via (k11 (ones (2*k) l) (c0 r)). cbn [pairs]. rewrite <- add_pair.
  last (IH _). all:lia.
Qed.
Lemma kloop k l r : runs code14 (4*k+8)
  (CL (ones 2 (ones (2*k+2) l)) K (ones 2 r)) (CL l K (c0 (crop (S k) r))).
Proof.
  via (k11 (ones (2*k+2) l) (ones 2 r)). replace (2*k+2) with (2*S k) by lia.
  last (kflip (S k) l (finish3 r)). all:lia.
Qed.
Lemma erase p r : runs code14 (2*p) (CL (blocks p) E r) (CL nil E (zeros (2*p) r)).
Proof.
  revert r. induction p; intros r; [reflexivity|]. via (e10 (blocks p) r).
  replace (2*S p) with (2*p+2) by lia. rewrite <- zeros_cat.
  last (IHp _). all:lia.
Qed.
Lemma even14 p k t : runs code14 (4*k+15)
  (yk (S p) k (zeros 4 t)) (xx p 1 (c0 (crop (S k) t))).
Proof.
  via (i0000 (ones (2*k+2) (blocks (S p))) t).
  via (kloop k (blocks (S p)) t). last (k0h (blocks p) _). all:lia.
Qed.
Lemma odd14 p m t : 1<=p -> runs code14 (4*m+2*p+274)
  (yy p (2*m+3) (zeros 4 t)) (head14 (zeros (2*p-2) (crop (S m) t))).
Proof.
  intro Hp. replace (2*m+3) with (2*m+2+1) by lia.
  via (i0000 (ones (2*m+2+1) (blocks p)) t). rewrite <- ones_cat.
  via (kloop m (c1 (blocks p)) t). via (k1e (blocks p) _).
  via (erase p (c0 (c0 (crop (S m) t)))).
  change (c0 (c0 (crop (S m) t))) with (zeros 2 (crop (S m) t)).
  rewrite zeros_cat. replace (2*p+2) with (4+(2*p-2)) by lia.
  rewrite <- zeros_cat. last (link14 _). all:lia.
Qed.
Lemma split14 p m t : runs code14 (2*m+8)
   (yy (S p) (2*m+3) (c1 t)) (xx p 2 (c0 (pairs (S m) t))).
Proof.
  unfold yy. replace (2*m+3) with (2*S m+1) by lia.
  change (CR (ones (2*S m+1) (blocks (S p))) I (c1 t))
    with (CL (ones (S (2*S m+1)) (blocks (S p))) I t).
  replace (S (2*S m+1)) with (2*S (S m)) by lia.
  via (leftI true (S (S m)) (blocks (S p)) t).
  via (i01f (c1 (blocks p)) (c0 (pairs (S m) t))).
  last (h1 true (blocks p) (pairs 1 (c0 (pairs (S m) t)))). all:lia.
Qed.
Lemma short14 p u z : runs code14 (u+3)
  (yy p u (c0 (c1 z))) (xx p (S u) z).
Proof.
  via (i01f (ones u (blocks p)) z).
  unfold xx. cbn [ones]. rewrite <- c1_comm. last (leftH true u (blocks p) _). all:lia.
Qed.
Print Assumptions boot14.
Print Assumptions link14.
Print Assumptions even14.
Print Assumptions odd14.
Print Assumptions split14.
Print Assumptions short14.
