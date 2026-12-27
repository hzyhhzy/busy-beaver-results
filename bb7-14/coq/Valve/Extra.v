From Valve Require Export Runs.
From Higher Require Import Brass BrassScale.
From Wiki Require Import Scale.

(* A small per-call increase is repeated even at the very last rank.
   Bound it independently of the charge of the preceding machine. *)
Lemma add_spent f p q d : (forall n,p n+d<=q n) ->
 forall k n,spent f p k n+k*d<=spent f q k n.
Proof.
 intros step k n. induction k; [cbn;lia|].
 cbn [spent]. specialize (step (Nat.iter k f n)). rewrite Nat.mul_succ_l. lia.
Qed.

Lemma next_cost f p q d b k : (forall n,p n+d<=q n) ->
 forall n,costs f p b (S k) n + (3*n+3)*d <= costs f q b (S k) n.
Proof.
 intros step.
 assert (every:forall i n,costs f p b i n+d<=costs f q b i n).
 { intro i. induction i;[exact step|]. intro n. cbn [costs]. unfold up.
   pose proof (add_spent (bands f i) _ _ d IHi (3*n+3) 0).
   assert (d<=(3*n+3)*d) by nia. lia. }
 intro n. cbn [costs]. unfold up.
 pose proof (add_spent (bands f k) _ _ d (every k) (3*n+3) 0). lia.
Qed.

Lemma base_prices n :
 Brass.price1 n + 2 <= Runs.price1 false n /\
 Runs.price1 false n + 2 <= Runs.price1 true n.
Proof.
 assert (a:forall y,Brass.price0 y+0<=Runs.price0 false y).
 { intro y. unfold Brass.price0,Runs.price0,Runs.extra. lia. }
 assert (b:forall y,Runs.price0 false y+0<=Runs.price0 true y).
 { intro y. unfold Runs.price0,Runs.extra. lia. }
 pose proof (next_cost base0 _ _ 0 0 (2*n) a 0).
 pose proof (next_cost base0 _ _ 0 0 (2*n) b 0).
 unfold Brass.price1,Runs.price1,Brass.fee0,Runs.fee0,Runs.extra.
 replace (2*n+1) with (S(2*n)) by lia. lia.
Qed.

Local Opaque base0 base1 Fww rise rank twice.
Definition penultimate k := bands base1 k (bands base1 k 0).
Lemma large_input k : rank twice k k <= penultimate k.
Proof.
 eapply Nat.le_trans;[exact (BrassScale.below k k k (Nat.le_refl _))|].
 eapply bands_lower;[exact b1_fast|exact b1_lower|].
 pose proof (bands_start _ k b1_fast). lia.
Qed.

Lemma final_call p q k : (forall n,p n+2<=q n) ->
 costs base1 p 1 (S(S k)) 0 + 6*rank twice (S k) (S k) + 6 <=
 costs base1 q 1 (S(S k)) 0.
Proof.
 intro step.
 pose proof (next_cost base1 p q 2 1 k step 0) as first.
 pose proof (next_cost base1 p q 2 1 k step (bands base1 (S k) 0)) as second.
 pose proof (next_cost base1 p q 2 1 k step (penultimate (S k))) as last.
 pose proof (large_input (S k)).
 change (up (3*(S k)+1) (bands base1 (S k)) (costs base1 p 1 (S k)) 0 +
    6*rank twice (S k) (S k)+6 <=
    up (3*(S k)+1) (bands base1 (S k)) (costs base1 q 1 (S k)) 0).
 unfold up. replace (3*0+3) with 3 by lia. cbn [spent].
 change (Nat.iter 2 (bands base1 (S k)) 0) with (penultimate (S k)).
 change (Nat.iter 1 (bands base1 (S k)) 0) with (bands base1 (S k) 0).
 change (Nat.iter 0 (bands base1 (S k)) 0) with 0.
 lia.
Qed.

Local Opaque seed.
Definition gap := 6*rank twice (2*seed+2) (2*seed+2).
Lemma fees p q : (forall n,p n+2<=q n) ->
 costs base1 p 1 1 0 + 6 <= costs base1 q 1 1 0 /\
 costs base1 p 1 (2*seed+3) 0 + gap + 6 <= costs base1 q 1 (2*seed+3) 0.
Proof.
 intro step. split.
 - exact (next_cost base1 p q 2 1 0 step 0).
 - unfold gap. replace (2*seed+3) with (S (S(2*seed+1))) by lia.
   replace (2*seed+2) with (S(2*seed+1)) by lia.
   exact (final_call p q (2*seed+1) step).
Qed.

Local Opaque gap bands costs.
Theorem times :
 Brass.elapsed + gap + 17 <= Runs.elapsed false /\
 Runs.elapsed false + gap + 11 <= Runs.elapsed true.
Proof.
 destruct (fees _ _ (fun n=>proj1 (base_prices n))) as [a b].
 destruct (fees _ _ (fun n=>proj2 (base_prices n))) as [c d].
 unfold Brass.elapsed,Runs.elapsed,Brass.charge,Runs.charge,Brass.fee1,Runs.fee1.
 unfold Runs.extra,Runs.opening,Runs.tip. lia.
Qed.
Print Assumptions add_spent.
Print Assumptions base_prices.
Print Assumptions large_input.
Print Assumptions final_call.
Print Assumptions times.
