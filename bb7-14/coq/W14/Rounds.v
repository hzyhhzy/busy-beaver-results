From Wide Require Import Core.
From W14 Require Export Switch.

Definition v_zero n := 4*n+10+wait_odd n.
Definition one_tail n := 4*n+11.
Definition no_tail n := 4*n+9.
(* After one return, the next call index is one plus the previous output. *)
Definition idle (n:nat) := n.
Definition descend k := down diag idle k 0.
Definition first_fee k := tails diag v_zero one_tail k 0.
Definition last_fee k := tails diag v_zero no_tail k 0.
Lemma no_guard : closed free diag.
Proof. exact (fun _ _ => Logic.I). Qed.
Lemma call_zero : vpath free 0 diag v_zero.
Proof.
  intros n z _. exact (cat (gate_v n z) (odd_call n z)).
Qed.
Lemma restart k z : runs body (first_fee k) (X (2*k) 0 (R (U z)))
                             (repeat_at (descend k) z).
Proof.
  rewrite <-(Nat.add_0_r (2*k)).
  exact (run_r free diag v_zero 0 Logic.I no_guard call_zero
       idle one_tail (U z) (fun x=>repeat_at x z) (fun n _=>gate_r n z) k 0 Logic.I).
Qed.
Lemma finish_call k : runs body (last_fee k) (X (2*k) 0 (R nil)) (stop (descend k)).
Proof.
  rewrite <-(Nat.add_0_r (2*k)).
  exact (run_r free diag v_zero 0 Logic.I no_guard call_zero
       idle no_tail nil stop (fun n _=>gate_stop n) k 0 Logic.I).
Qed.
Definition later n := descend (S n).
Definition fee k m :=
  spent (fun i=>S (descend i)) first_fee k m +
  last_fee (Nat.iter k (fun i=>S (descend i)) m).
Definition result k m := descend (Nat.iter k (fun i=>S (descend i)) m).

Lemma step_cost f c k m :
  spent f c (S k) m = c m + spent f c k (f m).
Proof.
  induction k as [|k IH]; [cbn;lia|].
  change (spent f c (S k) m+c (Nat.iter (S k) f m) =
             c m + (spent f c k (f m)+c (Nat.iter k f (f m)))).
  rewrite IH,iter_shift,Nat.add_assoc. reflexivity.
Qed.
Lemma step_index (f:nat->nat) k m : Nat.iter (S k) f m = Nat.iter k f (f m).
Proof. rewrite iter_shift. reflexivity. Qed.
Lemma stage k m :
   runs body (fee k m) (X (2*m) 0 (R (ones k nil))) (stop (result k m)).
Proof.
  revert m. induction k as [|k IH];intro m.
  - exact (finish_call m).
  - unfold fee,result. rewrite step_cost,step_index,<-Nat.add_assoc.
    via (restart m (ones k nil)). unfold repeat_at. last (IH (S (descend m))).
    all:lia.
Qed.
Definition duration := 135 + fee 10 3.
Definition credit := 2*result 10 3+5.
Lemma score_stop n : score (stop n)=2*n+5.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque result fee.
Theorem blank_run : achieves standard duration credit.
Proof.
  pose proof (trans_run iso (cat init (stage 10 3))) as run.
  exists (translate rename true (stop (result 10 3))).
  split; [exact run|]. split; [reflexivity|]. rewrite trans_score. exact (score_stop _).
Qed.
Lemma beats_score : credit+118<=duration.
Proof.
  pose proof (time_score (stage 10 3)) as H.
  rewrite score_stop in H.
  change (2*result 10 3+5<=17+fee 10 3) in H.
  unfold credit,duration. lia.
Qed.
Print Assumptions stage.
Print Assumptions blank_run.
Print Assumptions beats_score.
