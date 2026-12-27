From Beyond Require Export Walk.
Local Opaque W.

(* Stack13, proof order A B C ... L Mm, starts in F. *)
Definition box k t := pairs (S k) (c1 t).
Definition launch13 z := xx 6 4 (c0 (pairs 1 (c0 z))).
Lemma boot13 : runs code13 377 (blank F) (launch13 (c0 (pairs 4 nil))).
Proof. reflexivity. Qed.
Lemma link13 z : runs code13 182 (yy 0 3 (pairs 5 z)) (launch13 z).
Proof. destruct z; reflexivity. Qed.

Lemma i0101 l r : runs code13 7
  (CR l I (c0 (c1 (c0 (c1 r))))) (CL l H (ones 3 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma i0100101 l r : runs code13 13
  (CR l I (c0 (pairs 1 (c0 (c1 (c0 (c1 r))))))) (CL l H (pairs 1 (ones 4 (c0 r)))).
Proof. destruct l,r; reflexivity. Qed.
Lemma i00s l r : runs code13 3 (CR l I (c0 (c0 r))) (CL l L (c0 (c1 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma l11 l r : runs code13 2 (CL (c1 (c1 l)) L r) (CL l L (c0 (c1 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma l10 l r : runs code13 2 (CL (c0 (c1 l)) L r) (CL l L (pairs 1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma l000 r : runs code13 5 (CL nil L r) (yy 0 3 r).
Proof. destruct r; reflexivity. Qed.
Lemma l01 l r : runs code13 2 (CL (c1 (c0 l)) L r) (CR (c1 l) Tape.Z (c1 r)).
Proof. destruct l,r; reflexivity. Qed.

Lemma leftL k l r : runs code13 (2*k)
  (CL (ones (2*k) l) L (c0 r)) (CL l L (c0 (pairs k r))).
Proof.
  revert r. induction k as [|k IH]; intros r; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  via (l11 (ones (2*k) l) (c0 r)). cbn [pairs]. rewrite <- add_pair.
  last (IH _). all:lia.
Qed.
Lemma lblocks p r : runs code13 (2*p)
  (CL (blocks p) L r) (CL nil L (pairs p r)).
Proof.
  revert r. induction p; intros r; [reflexivity|].
  via (l10 (blocks p) r). cbn [pairs]. rewrite <- add_pair.
  last (IHp _). all:lia.
Qed.
Lemma reload13 p k z : 5<=p ->
  runs code13 (2*k+2*p+192) (yk p k (c0 (c0 z)))
    (launch13 (pairs (p-5) (c0 (box k z)))).
Proof.
  intro Hp. unfold yk. replace (2*k+2) with (2*S k) by lia.
  via (i00s (ones (2*S k) (blocks p)) z).
  via (leftL (S k) (blocks p) (c1 z)). via (lblocks p (c0 (box k z))).
  via (l000 (pairs p (c0 (box k z)))).
  replace (pairs p (c0 (box k z))) with (pairs 5 (pairs (p-5) (c0 (box k z))))
    by (rewrite pairs_plus; replace (5+(p-5)) with p by lia; reflexivity).
  last (link13 _). all:fold Nat.add; lia.
Qed.
Lemma halt13 p k t : exists y, state y=Tape.Z /\
  runs code13 (2*k+7) (yy p (2*k+3) (c0 (c0 t))) y.
Proof.
  exists (CR (c1 (pop (blocks p))) Tape.Z (c1 (c0 (box k t)))).
  split; [reflexivity|]. replace (2*k+3) with (2*S k+1) by lia.
  via (i00s (ones (2*S k+1) (blocks p)) t). rewrite <- ones_cat.
  via (leftL (S k) (c1 (blocks p)) (c1 t)).
  rewrite <- (blocks0 p) at 1. last (l01 _ _). all:fold Nat.add; lia.
Qed.
Lemma odd13 p m z : runs code13 (2*m+12)
   (yy (S p) (2*m+3) (pairs 1 z)) (xx p 4 (c0 (pairs m (c0 z)))).
Proof.
  unfold yy. replace (2*m+3) with (2*S m+1) by lia.
  change (CR (ones (2*S m+1) (blocks (S p))) I (pairs 1 z))
    with (CL (ones (S (2*S m+1)) (blocks (S p))) I (c0 z)).
  replace (S (2*S m+1)) with (2*S (S m)) by lia.
  via (leftI false (S (S m)) (blocks (S p)) (c0 z)).
  via (i0101 (c1 (blocks p)) (c0 (pairs m (c0 z)))).
  last (h1 false (blocks p) (ones 3 (c0 (c0 (pairs m (c0 z)))))). all:lia.
Qed.
Lemma two13 p u z : runs code13 (u+7)
  (yy p u (c0 (pairs 2 z))) (xx p (S (S (S u))) (c0 z)).
Proof.
  via (i0101 (ones u (blocks p)) (c0 z)).
  unfold xx. cbn [ones]. rewrite <- !c1_comm. last (leftH false u (blocks p) _). all:lia.
Qed.
Lemma last13 p u a z : runs code13 (u+13)
 (yy p u (c0 (pairs 1 (c0 (pairs (S (S a)) (c1 z))))))
 (xx p (S u) (ones 4 (c0 (c0 (pairs a (c1 z)))))).
Proof.
  via (i0100101 (ones u (blocks p)) (c0 (pairs a (c1 z)))).
  unfold xx. cbn [ones]. rewrite <- c1_comm. last (leftH false u (blocks p) _). all:lia.
Qed.
Print Assumptions boot13.
Print Assumptions reload13.
Print Assumptions halt13.
Print Assumptions odd13.
Print Assumptions two13.
Print Assumptions last13.
