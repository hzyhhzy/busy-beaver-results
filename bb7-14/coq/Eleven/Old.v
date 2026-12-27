From Eleven Require Export Ops.

Lemma pre p m z : runs c4 (2*m+8)
    (yy (S p) (2*m+3) (zeros 3 z))
    (xx p 2 (pairs (S m) (c1 (c1 (c0 z))))).
Proof.
  unfold yy. replace (2*m+3) with (2*(S m)+1) by lia.
  rewrite <-ones_cat. via (start_i _ (c0 z)).
  via (leftI (S m) _ _). via (i01 (c1 (blocks p)) _).
  last (h1 (blocks p) _). all:lia.
Qed.

Local Opaque W.
Lemma basic p m z : fees c4 Fw 6
    (yy (S p) (2*m+3) (zeros 3 z))
    (cc (p+S m+1) (W (p+S m) (W p 1)) z).
Proof.
  assert (H:fees c4 Fw 1 (yy (S p) (2*m+3) (zeros 3 z))
                  (xx p 2 (pairs (S m) (c1 (c1 (c0 z)))))).
  { apply scan_fw. eapply pay_scan; [apply pre|]. rewrite score_y;intros;nia. }
  thenfee H. thenfee (call p 1 _). thenfee (cscan p _ (S m) _).
  thenfee (edge _ _ (c0 z)). endfee (cscan _ _ 1 z).
Qed.
Lemma advance p m k z : fees c4 Fw 7
    (phase0 (S p) (2*m+1) (4+k) z)
    (phase0 (p+S m+1) (W (p+S m) (W p 1)) k z).
Proof.
  unfold phase0. replace (2*m+1+2) with (2*m+3) by lia.
  thenfee (basic p m (c0 (zeros k z))).
  pose proof (grow (p+S m+1) (W (p+S m) (W p 1)) 0 (zeros k z)) as hg.
  rewrite Nat.add_0_r in hg. endfee hg.
Qed.
Lemma forward p b : exists d, W (2*p+S (2*b+1)) (W (2*p) 1)=4*d+3.
Proof.
  replace (2*p+S (2*b+1)) with (2*p+1+2*b+1) by lia.
  exact (second_height p b).
Qed.

(* An odd stack and a width 4b+3 survive each group of four zeros. *)
Definition line0 p b k z := phase0 (2*p+1) (4*b+3) k z.
Lemma step4 p b k z : exists x y, fees c4 Fw 7
    (line0 p b (4+k) z) (line0 x y k z).
Proof.
  destruct (forward p b) as [d Hd]. exists (p+b+1), d. unfold line0.
  replace (2*(p+b+1)+1) with (2*p+S (2*b+1)+1) by lia.
  rewrite <-Hd. replace (4*b+3) with (2*(2*b+1)+1) by lia.
  replace (2*p+1) with (S (2*p)) by lia. apply advance.
Qed.
Lemma repeated i p b k z : exists x y, fees c4 Fw (7*i)
    (line0 p b (4*i+k) z) (line0 x y k z).
Proof.
  revert p b. induction i as [|i IH];intros p b.
  - exists p,b;apply fees_nil.
  - destruct (step4 p b (4*i+k) z) as [u [v st]].
    destruct (IH u v) as [x [y loop]]. exists x,y.
    replace (4*S i+k) with (4+(4*i+k)) by lia.
    thenfee st. endfee loop. all:lia.
Qed.
Lemma last3 p b m z : exists x y, fees c4 Fw 7
    (line0 p b 3 (pairs m (c0 z)))
    (yy (2*x+1+m) (4*y+5) z).
Proof.
  destruct (forward p b) as [d Hd]. exists (p+b+1),d.
  unfold line0,phase0.
  replace (2*(p+b+1)+1) with (2*p+S (2*b+1)+1) by lia.
  replace (4*d+5) with ((4*d+3)+2) by lia. rewrite <-Hd.
  replace (4*b+3+2) with (2*(2*b+1)+3) by lia.
  replace (2*p+1) with (S (2*p)) by lia.
  thenfee (basic _ _ _). endfee (grow _ _ m _).
Qed.
Print Assumptions repeated.
Print Assumptions last3.
