From Eleven Require Export Stock.

Lemma c_23 : W 2 3=362. Proof. vm_compute;reflexivity. Qed.
Lemma c_24 : W 2 (W 0 1)=1091. Proof. vm_compute; reflexivity. Qed.
Lemma c_21 : W 2 1=38. Proof. vm_compute;reflexivity. Qed.
Local Opaque W.

Definition buffer := pairs 180 mark.
Lemma open_a : fees c4 Fw 5 (blank J) (phase0 1 3 7 buffer).
Proof.
  thenfee initial_fee. thenfee (call_grow 2 3 1 nil).
  rewrite c_23. thenfee (fresh_fee 3 180). endfee (bank_fee 3 _).
Qed.
Lemma open_b : fees c4 Fw 13 (phase0 1 3 7 buffer)
      (cc 549 (W 548 38) buffer).
Proof.
  pose proof (advance 0 1 3 buffer) as Ha.
  change (fees c4 Fw 7 (phase0 1 3 7 buffer)
                      (phase0 3 (W 2 (W 0 1)) 3 buffer)) in Ha.
  rewrite c_24 in Ha. thenfee Ha.
  pose proof (basic 2 545 buffer) as Hg. rewrite c_21 in Hg. endfee Hg.
Qed.
Definition peak := W 729 (W 548 38).
Lemma open_c : fees c4 Fw 4 (cc 549 (W 548 38) buffer)
                          (yy 730 (peak+2) nil).
Proof.
  thenfee (cscan 549 _ 180 mark). thenfee (edge 729 _ nil).
  endfee (grow 729 _ 1 nil).
Qed.
Lemma open_d : exists n p b, fees c4 Fw (1+(1+7*365))
       (yy 730 (peak+2) nil) (row p b (pairs (2*n) mark)).
Proof.
  destruct startup_parity as [n Hn].
  destruct (climb_even 365 (pairs (2*n) mark)) as [p [b H]].
  exists n,p,b. unfold peak. rewrite Hn.
  replace (4*n+2+2) with (2*(2*n)+4) by lia.
  thenfee (fresh_fee 730 _). endfee H.
Qed.

Lemma startup : exists n p b, fees c4 Fw 2579
      (blank J) (row p b (pairs (2*n) mark)).
Proof.
  destruct open_d as [n [p [b Ld]]]. exists n,p,b.
  thenfee open_a. thenfee open_b. thenfee open_c. endfee Ld.
Qed.
Print Assumptions startup.
