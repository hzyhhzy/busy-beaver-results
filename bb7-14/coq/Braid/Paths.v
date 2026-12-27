From Higher Require Import Core.
From Braid Require Export Switch.

Definition v_zero n:=4*n+8+wait_odd n.
Definition idle (n:nat):=n.
Definition descend k:=down diag idle k 0.
Definition scan_cost k:=tails diag v_zero (fun _=>0) k 0.
Definition seed:=descend 2.
Definition turn n:=descend (n+2).
Definition price n:=4*n+21+scan_cost (n+2).
Definition count0 n:=(2*n-1)/3.
Definition after n:=Nat.iter (count0 n) turn seed.
Definition batch n:=turn (after n).
Definition cost n:=6*n+14+((21+scan_cost 2)+spent turn price (count0 n) seed).
Definition end_cost n d:=4*after n+d+scan_cost (after n+2).
Definition first:=batch seed.
Definition second:=batch first.
Definition final:=after second.
Definition points:=2*final+8.
Definition duration:=37+(scan_cost 2+((cost seed+end_cost seed 29)+
 ((cost first+end_cost first 37)+(cost second+(4*final+14))))).

Lemma no_guard : closed free diag.
Proof. exact (fun _ _=>Logic.I). Qed.
Lemma call_zero : vpath free 0 diag v_zero.
Proof.
 intros n z _. exact (cat (gate_v n z) (odd_call n z)).
Qed.
Lemma arrive k z : runs body (scan_cost k)
          (X (2*k) 0 (R z)) (X 0 (descend k) (R z)).
Proof.
 rewrite <-(Nat.add_0_r (2*k)).
 exact (run_r free diag v_zero 0 Logic.I no_guard call_zero
      idle (fun _=>0) z (fun n=>X 0 n (R z)) (fun n _=>eq_refl) k 0 Logic.I).
Qed.
Lemma cycle n z : runs body (price n)
 (X 0 n (R (zeros 3 z))) (X 0 (turn n) (R z)).
Proof. exact (cat (more n z) (arrive (n+2) z)). Qed.
Lemma cycles k n z : runs body (spent turn price k n)
 (X 0 n (R (zeros (3*k) z))) (X 0 (Nat.iter k turn n) (R z)).
Proof.
 revert z. induction k;intro z;[reflexivity|].
 replace (3*S k) with (3*k+3) by lia. rewrite <-zeros_cat.
 exact (cat (IHk (zeros 3 z)) (cycle _ z)).
Qed.
Local Opaque descend scan_cost.
Lemma prepare k z :
 runs body (21+scan_cost 2) (X 0 0 (R (zeros (3*k+4) (U (c0 z)))))
 (X 0 seed (R (zeros (3*k) (residual z)))).
Proof.
 replace (3*k+4) with (3+(3*k+1)) by lia.
 rewrite <- (zeros_cat 3 (3*k+1)), <- (zeros_cat (3*k) 1). exact (cycle 0 (zeros (3*k) (residual z))).
Qed.
Local Opaque seed turn price count0 scan_cost.
Lemma reload n z : 2*n=3*count0 n+1 ->
 runs body (cost n) (X 0 n (R (U z))) (X 0 (after n) (R (residual z))).
Proof.
 intro h. unfold cost.
 via (load n z). replace (2*n+3) with (3*count0 n+4) by lia.
 last (cat (prepare (count0 n) z) (cycles (count0 n) seed (residual z))). all:lia.
Qed.
Print Assumptions arrive.
Print Assumptions cycles.
Print Assumptions reload.
