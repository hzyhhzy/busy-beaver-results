From Higher Require Import Core.
From Braid Require Export Results.
From Cord Require Export Gates.

(* The same recursion and its exact fees, now starting six
   elementary steps into a call. *)
Lemma keep : closed free diag.
Proof. exact (fun _ _ => Logic.I). Qed.
Lemma fresh : vpath free 0 diag v_zero.
Proof. intros n z _. exact (cat (gate_v n z) (odd_call n z)). Qed.
Lemma arrive k z : runs body (scan_cost k)
          (X (2*k) 0 (R z)) (X 0 (descend k) (R z)).
Proof.
 rewrite <-(Nat.add_0_r (2*k)).
 exact (run_r free diag v_zero 0 Logic.I keep fresh
      idle (fun _=>0) z (fun n=>X 0 n (R z)) (fun n _=>eq_refl) k 0 Logic.I).
Qed.
Definition back n:=scan_cost (n+2)-6.
Lemma cost_eq n : scan_cost (n+2)=6+back n.
Proof.
 unfold back. assert (e:6<=scan_cost (n+2)).
 { replace (n+2) with (S(S n)) by lia.
   unfold scan_cost. cbn [Braid.Return.tails]. unfold Braid.Return.spent0. lia. }
 lia.
Qed.
Lemma skip n z t d : runs body (6+t) (X (2*(n+2)) 0 (R z)) d ->
 runs body t (ready n z) d.
Proof.
 unfold ready. replace (2*(n+2)) with (S(S(2*(n+1)))) by lia.
 destruct z;exact (fun h=>h).
Qed.
Lemma regain n z : runs body (back n) (ready n z) (X 0 (turn n) (R z)).
Proof. apply skip. rewrite <-cost_eq. exact (arrive (n+2) z). Qed.
Local Opaque descend scan_cost.
Lemma zero_turn : turn 0=seed.
Proof. unfold turn,seed. reflexivity. Qed.
Local Opaque turn seed back.
Lemma reset z : runs body (back 0) (ready 0 z) (X 0 seed (R z)).
Proof. rewrite <-zero_turn. exact (regain 0 z). Qed.
Definition one n:=4*n+15+back n.
Lemma cycle n z : runs body (one n)
 (X 0 n (R (zeros 3 z))) (X 0 (turn n) (R z)).
Proof. exact (cat (normal n z) (regain n z)). Qed.
Lemma cycles k n z : runs body (spent turn one k n)
 (X 0 n (R (zeros (3*k) z))) (X 0 (Nat.iter k turn n) (R z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 replace (3*S k) with (3*k+3) by lia. rewrite <-zeros_cat.
 exact (cat (IHk (zeros 3 z)) (cycle _ z)).
Qed.
Definition cost0 k:=back 0+spent turn one k seed.
Lemma do_batch k z :
 runs body (cost0 k) (ready 0 (zeros (3*k) z)) (X 0 (width k) (R z)).
Proof. exact (cat (reset _) (cycles k seed z)). Qed.
Definition first:=width (Braid.Paths.count0 seed).
Definition second:=width (S(Braid.Paths.count0 first)).
Definition third:=width (S(S(Braid.Paths.count0 second))).
Definition final:=width (Braid.Paths.count0 third).
Definition points:=2*final+6.
Definition duration:=34+(back 0+
 ((6*seed+32+cost0 (Braid.Paths.count0 seed))+
  ((10*first+54+cost0 (S(Braid.Paths.count0 first)))+
   ((10*second+56+cost0 (S(S(Braid.Paths.count0 second))))+
    ((6*third+30+cost0 (Braid.Paths.count0 third))+(4*final+10)))))).
Print Assumptions arrive.
Print Assumptions cost_eq.
Print Assumptions do_batch.
