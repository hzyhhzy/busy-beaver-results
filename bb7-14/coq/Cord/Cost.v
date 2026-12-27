From Cord Require Export Gap.
From Braid Require Import Paths Growth.

(* Bill Braid13 by the final width, so a comparison includes the
   cost of resetting the width at each batch. *)
Lemma smaller i n :
 Braid.Return.tails Braid.Return.diag v_zero (fun _=>0) i n <=
 Braid.Return.tails Braid.Return.diag v_zero (fun x=>4*x+0) i n.
Proof.
 revert n. induction i;intro n;[apply Nat.le_0_l|].
 cbn [Braid.Return.tails]. apply Nat.add_le_mono_l. apply IHi.
Qed.
Definition amount x:=Wide.Bounds.budget (3*x).
Lemma at_most k : scan_cost k<=amount (descend k).
Proof.
 pose proof (Helix.Bound.price_compare k 0 9) as a.
 change (Braid.Return.tails Braid.Return.diag v_zero (fun x=>4*x+0) k 0 +
  2*descend k+9<=W13.Rounds.last_fee k+2+0) in a.
 pose proof (Wide.Gap.last_bound k) as t.
 change (W13.Rounds.last_fee k<=amount (descend k)) in t.
 pose proof (smaller k 0). unfold scan_cost. lia.
Qed.
Lemma mono_amt x y : x<=y -> amount x<=amount y.
Proof. intro h. apply Wide.Bounds.bud_mono. lia. Qed.
Lemma amt x : 48*x+48<=amount x.
Proof. unfold amount. pose proof (Wide.Bounds.bud_large (3*x)). lia. Qed.
Lemma step_amt x y : x<y ->4*amount x+3<=amount y.
Proof. intro h. exact (Wide.Bounds.before_budget (3*y) (3*x) ltac:(lia)). Qed.
Lemma per_step n : price n+2*amount n<=2*amount (turn n).
Proof.
 pose proof (at_most (n+2)) as a. change (scan_cost (n+2)<=amount (turn n)) in a.
 pose proof (step_amt n (turn n) ltac:(pose proof (grow n);lia)).
 pose proof (amt n). unfold price. lia.
Qed.
Local Opaque amount turn price.
Lemma per_loop i : spent turn price i seed<=2*amount (width i).
Proof.
 induction i;[apply Nat.le_0_l|].
 change (spent turn price i seed+price (width i)<=2*amount (turn (width i))).
 pose proof (per_step (width i)). lia.
Qed.
Lemma seed_cost : scan_cost 2<=amount seed.
Proof. exact (at_most 2). Qed.
Local Opaque seed.
Lemma rounds_big n : good n -> n<=after n.
Proof.
 intro h. pose proof (Braid.Parity.size _ h).
 pose proof (Braid.Growth.enough (Braid.Paths.count0 n)).
 change (n<=width (Braid.Paths.count0 n)). lia.
Qed.
Lemma group_cost n b : n<=b -> seed<=b -> after n<=b -> cost n<=4*amount b.
Proof.
 intros e h r. pose proof (mono_amt _ _ h). pose proof seed_cost.
 pose proof (mono_amt _ _ r). pose proof (amt b).
 pose proof (per_loop (Braid.Paths.count0 n)) as a.
 change (spent turn price (Braid.Paths.count0 n) seed<=2*amount (after n)) in a.
 unfold cost. lia.
Qed.
Lemma close n d b : d<=37 -> batch n<=b -> end_cost n d<=2*amount b.
Proof.
 intros h g. pose proof (at_most (after n+2)) as b1. change (scan_cost (after n+2)<=amount (batch n)) in b1.
 pose proof (mono_amt _ _ g). pose proof (amt b).
 pose proof (grow (after n)) as q. change (4*after n+4<=batch n) in q. unfold end_cost. lia.
Qed.
Lemma increase n : after n<=batch n.
Proof. unfold batch. pose proof (grow (after n)). lia. Qed.
Local Opaque scan_cost cost batch after end_cost Braid.Paths.count0.
Lemma ordered : seed<=first /\ first<=second /\ second<=final.
Proof.
 pose proof (rounds_big _ seed_good).
 pose proof (rounds_big _ (batch_good seed)).
 pose proof (rounds_big _ (batch_good first)).
 pose proof (increase seed). pose proof (increase first).
 unfold final,second,first in *. lia.
Qed.
Lemma bill : duration<=20*amount final.
Proof.
 destruct ordered as [a [b c]].
 pose proof (increase seed) as e. fold first in e.
 pose proof (increase first) as g. fold second in g.
 pose proof (group_cost seed final ltac:(lia) ltac:(lia) ltac:(lia)).
 pose proof (group_cost first final ltac:(lia) ltac:(lia) ltac:(lia)).
 pose proof (group_cost second final ltac:(lia) ltac:(lia) (Nat.le_refl _)).
 pose proof (close seed 29 final ltac:(lia) ltac:(fold first;lia)).
 pose proof (close first 37 final ltac:(lia) ltac:(fold second;lia)).
 pose proof (mono_amt seed final ltac:(lia)). pose proof seed_cost.
 pose proof (amt final). unfold duration. lia.
Qed.
Local Opaque duration first second final Fww.
Local Transparent amount.
Lemma cover x : 68<=x ->20*amount x<=Fww x.
Proof.
 intro h. eapply Nat.le_trans;[|exact (Fww_mono (x+1-2) x ltac:(lia))].
 eapply Nat.le_trans;[|exact (Nat.lt_le_incl _ _ (Wide.Gap.budget_lt (x+1) ltac:(lia)))].
 unfold amount.
 pose proof (Wide.Bounds.bud_grow (3*x)).
 pose proof (Wide.Bounds.bud_grow (S(3*x))).
 pose proof (Wide.Bounds.before_budget (S(3*(x+1))) (S(S(3*x))) ltac:(lia)). lia.
Qed.
Lemma upper : duration<=Fww final.
Proof.
 destruct ordered as [a [b c]]. pose proof room.
 exact (Nat.le_trans _ _ _ bill (cover final ltac:(lia))).
Qed.
Print Assumptions at_most.
Print Assumptions bill.
Print Assumptions upper.
