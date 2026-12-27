From Wide Require Import Core.
From W14 Require Export Return.

(* All widths are twice their argument. In zero rank a scan of J
   consumes the first set bit. K discriminates 11 and 10. *)
Definition stop n := CR (ones (2*n+3) nil) Z (c1 (c1 nil)).
Definition repeat_at n z := X (2*(S n)) 0 (R z).
Lemma sweep j l r : runs body j (CR l J (zeros j r)) (CR (ones j l) J r).
Proof.
  revert l. induction j as [|j IH]; intro l; [reflexivity|].
  assert (s:runs body 1 (CR l J (zeros (S j) r)) (CR (c1 l) J (zeros j r))).
  { cbn [zeros]. unfold CR. rewrite top0,pop0. reflexivity. }
  via s. specialize (IH (c1 l)). rewrite c1_comm in IH. last IH.
Qed.
Lemma zero_scan k z : runs body (S k) (CL nil E (zeros k z))
                                     (CR (ones (S k) nil) J z).
Proof.
  assert (s:runs body 1 (CL nil E (zeros k z)) (CR (c1 nil) J (zeros k z))).
  { destruct (zeros k z);reflexivity. }
  via s. pose proof (sweep k (c1 nil) z) as e. rewrite c1_comm in e. last e. all:lia.
Qed.
Lemma pass_j k z : runs body 4 (CR (ones (S k) nil) J (c1 (c1 z)))
                                (X k 0 (R z)).
Proof. reflexivity. Qed.
Lemma gate_v n z :
   runs body (4*n+10) (X 0 n (V z)) (X (S (2*n)) 0 (R z)).
Proof.
  via (after_v _ _ _). via (zero_scan _ _).
  rewrite Nat.add_1_r. last (pass_j _ _). all:lia.
Qed.
Lemma gate_r n z :
   runs body (4*n+11) (X 0 n (R (U z))) (repeat_at n z).
Proof.
  via (after_r _ _ _). via (zero_scan _ _).
  unfold repeat_at. replace (2*S n) with (2*n+2) by lia.
  last (pass_j _ _). all:lia.
Qed.
Lemma gate_stop n :
   runs body (4*n+9) (X 0 n (R nil)) (stop n).
Proof.
  via (after_r _ _ _). via (zero_scan _ _).
  unfold stop. replace (2*n+3) with (S (2*n+2)) by lia.
  assert (e:runs body 2 (CR (ones (S (2*n+2)) nil) J (c1 nil))
                         (CR (ones (S (2*n+2)) nil) Z (c1 (c1 nil)))).
  { reflexivity. }
  last e. all:lia.
Qed.
Print Assumptions gate_v.
Print Assumptions gate_r.
Print Assumptions gate_stop.
