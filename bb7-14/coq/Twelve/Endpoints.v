From Twelve Require Export Congruence.

Lemma leftI k l r : runs old (2*k) (CL (ones (2*k) l) I r) (CL l I (pairs k r)).
Proof.
  revert r. induction k as [|k IH]; intros r; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  via (i11 (ones (2*k) l) r). cbn [pairs]. rewrite <- add_pair.
  last (IH _). all:lia.
Qed.
Lemma leftK k l r :
  runs old (8*k) (CL (ones (2*k) l) K (pairs 1 r)) (CL l K (pairs (S k) r)).
Proof.
  revert r. induction k as [|k IH]; intros r; [reflexivity|].
  replace (2*S k) with (S (S (2*k))) by lia.
  via (k11 (ones (2*k) l) r).
  replace (pairs (S (S k)) r) with (pairs (S k) (c1 (c0 r))) by apply add_pair.
  last (IH (c1 (c0 r))). all:lia.
Qed.
Lemma kblocks p r : runs old (2*p) (CL (blocks p) K r) (CL nil K (pairs p r)).
Proof.
  revert r. induction p as [|p IH]; intros r; [reflexivity|].
  via (k10 (blocks p) r). cbn [pairs]. rewrite <- add_pair.
  last (IH _). all:lia.
Qed.

(* Consume a single marker, split an odd block, consume two markers. *)
Lemma eat p k z : runs old (2*k+7)
   (yy (S p) (2*k+2) (c1 z)) (xx p 2 (pairs (S k) z)).
Proof.
  unfold yy. replace (2*k+2) with (2*S k) by lia.
  change (CR (ones (2*S k) (blocks (S p))) I (c1 z))
    with (CL (c1 (ones (2*S k) (blocks (S p)))) I z).
  rewrite <- c1_comm. via (leftI (S k) (c1 (blocks (S p))) z).
  via (i01 (c1 (blocks p)) _).
  last (h1 (blocks p) (c1 (c0 (pairs (S k) z)))). all:lia.
Qed.
Lemma split_odd p m z : runs old (2*m+14)
   (yy (S p) (2*m+3) (pairs 1 z)) (xx p 2 (c0 (pairs (S m) (c0 z)))).
Proof.
  unfold yy. replace (2*m+3) with (2*S m+1) by lia.
  change (CR (ones (2*S m+1) (blocks (S p))) I (pairs 1 z))
    with (CL (ones (S (2*S m+1)) (blocks (S p))) I (c0 z)).
  replace (S (2*S m+1)) with (2*S (S m)) by lia.
  via (leftI (S (S m)) (blocks (S p)) (c0 z)).
  via (i01010 (c1 (blocks p)) (pairs m (c0 z))).
  last (h1 (blocks p) (c1 (c0 (c0 (pairs (S m) (c0 z)))))). all:lia.
Qed.
Lemma two p u z : runs old (u+9)
  (yy p u (c0 (pairs 2 z))) (xx p (S u) (c0 (pairs 1 z))).
Proof.
  via (i01010 (ones u (blocks p)) z).
  unfold xx. cbn [ones]. rewrite <- c1_comm. last (leftH u (blocks p) _). all:lia.
Qed.

Definition yk p k := yy p (2*k+2).
Definition phasein p k d := yk p k (c0 (pairs d nil)).
Definition off p k := CR (c1 (c0 (c0 (c1 (ones (2*k+2) (blocks p)))))) Z nil.
Lemma last_pair p k : runs old 4 (phasein p k 1) (off p k).
Proof. exact (i0100 (ones (2*k+2) (blocks p)) nil). Qed.
Lemma reload p k z :
  runs old (8*k+2*p+252) (yk p k (c0 (c0 z)))
    (xx 4 2 (pairs 3 (c0 (c0 (pairs (p+k) z))))).
Proof.
  unfold yk. replace (2*k+2) with (2*S k) by lia.
  via (i00 (ones (2*S k) (blocks p)) z).
  via (leftK (S k) (blocks p) z). via (kblocks p (pairs (S (S k)) z)).
  rewrite pairs_plus. replace (p+S (S k)) with (S (S (p+k))) by lia.
  via (k00 nil (pairs 2 (pairs (p+k) z))).
  via (join4 (pairs 2 (pairs (p+k) z))).
  last (link (pairs (p+k) z)). all:fold Nat.add; lia.
Qed.

Local Opaque W.
Lemma launch p k j z : W p 1 = 2*k ->
  fees old Fw 2 (xx p 2 (pairs j (c0 z))) (yk (p+j) k z).
Proof.
  intros E. unfold yk. rewrite <- E. apply call_grow.
Qed.
Lemma one_mark p k k' t : W p 1 = 2*k' ->
  fees old Fw 3 (yk (S p) k (pairs 1 t)) (yk (S p+k) k' t).
Proof.
  intro E. assert (pre: fees old Fw 1 (yk (S p) k (pairs 1 t))
                                  (xx p 2 (pairs (S k) (c0 t)))).
  { apply scan_fw. eapply pay_scan; [exact (eat p k (c0 t))|].
    unfold yk. rewrite score_y. intros; nia. }
  thenfee pre. replace (S p+k) with (p+S k) by lia. apply launch. assumption.
Qed.
Lemma prep p k k' m t : W (S p) (2*k+2) = 2*m+1 -> W p 1 = 2*k' ->
  fees old Fw 6 (yk (S p) k (c0 (pairs 2 t)))
                    (yk p k' (pairs (S m) (c0 t))).
Proof.
  intros Mv Kv.
  assert (a:fees old Fw 1 (yk (S p) k (c0 (pairs 2 t)))
      (xx (S p) (S (2*k+2)) (c0 (pairs 1 t)))).
  { apply scan_fw. eapply pay_scan; [apply two|]. unfold yk; rewrite score_y. intros; nia. }
  pose proof (call_grow (S p) (2*k+2) 0 (pairs 1 t)) as b.
  rewrite Nat.add_0_r,Mv in b. replace (2*m+1+2) with (2*m+3) in b by lia.
  assert (c:fees old Fw 1 (yy (S p) (2*m+3) (pairs 1 t))
    (xx p 2 (c0 (pairs (S m) (c0 t))))).
  { apply scan_fw. eapply pay_scan; [apply split_odd|]. rewrite score_y. intros; nia. }
  pose proof (launch p k' 0 (pairs (S m) (c0 t)) Kv) as d. rewrite Nat.add_0_r in d.
  thenfee a. thenfee b. thenfee c. endfee d.
Qed.
Print Assumptions reload.
Print Assumptions prep.
