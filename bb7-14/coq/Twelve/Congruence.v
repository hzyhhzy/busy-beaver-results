From Twelve Require Export Inner.
From Coq Require Import ZArith.

(* Only nine bits are needed.  For the first eight iterations we gain
   one bit at each step, and thereafter the two classes are stable. *)
Lemma wstep p x : W (S p) (S x) = W p (W (S p) x).
Proof. reflexivity. Qed.
Lemma w1 x : W 1 x = 3*x+5.
Proof.
  induction x; [reflexivity|]. rewrite wstep.
  change (W 1 x + 3 = 3*S x+5). lia.
Qed.
Lemma w2 x : (2 * Z.of_nat (W 2 x) + 5 = 3 ^ (Z.of_nat x+3))%Z.
Proof.
  induction x as [|x IH]; [reflexivity|].
  rewrite wstep, w1, Nat2Z.inj_add, Nat2Z.inj_mul, (Nat2Z.inj_succ x).
  replace (Z.succ (Z.of_nat x)+3)%Z with (Z.succ (Z.of_nat x+3)) by lia.
  rewrite Z.pow_succ_r by lia. lia.
Qed.
Definition period a p c d :=
  (exists r:Z, (3^(Z.of_nat a+3) = 2*Z.of_nat c+5 + 2*Z.of_nat d*r)%Z) /\
  (exists s:Z, (3^Z.of_nat p = 1 + 2*Z.of_nat d*s)%Z).
Definition remc a p n := exists k, n=a+p*k.
Lemma lift2 a p c d : 0<d -> c<d -> period a p c d ->
  forall n, remc a p n -> remc c d (W 2 n).
Proof.
  intros D0 Cd [[r Er][s Es]] n [k ->].
  assert (Ht: exists z:Z,
    (3^(Z.of_nat (a+p*k)+3) = 2*Z.of_nat c+5 + 2*Z.of_nat d*z)%Z).
  { induction k as [|k [z IH]].
    - exists r. rewrite Nat.mul_0_r,Nat.add_0_r. exact Er.
    - exists (z+s*(2*Z.of_nat c+5+2*Z.of_nat d*z))%Z.
      replace (a+p*S k) with (a+p*k+p) by lia.
      rewrite Nat2Z.inj_add.
      replace (Z.of_nat (a+p*k)+Z.of_nat p+3)%Z
        with (Z.of_nat (a+p*k)+3+Z.of_nat p)%Z by lia.
      rewrite Z.pow_add_r by lia. rewrite IH, Es. ring. }
  destruct Ht as [z Hz]. rewrite <- w2 in Hz.
  assert (0<=z)%Z by nia.
  exists (Z.to_nat z). apply Nat2Z.inj.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by lia. lia.
Qed.
Ltac period_proof :=
  split; match goal with
  | |- exists r : Z, ?x = (?y + ?b * r)%Z =>
      exists ((x-y)/b)%Z; vm_compute; reflexivity
  end.

Lemma w30 : W 3 0 = W 2 2. Proof. reflexivity. Qed.
Lemma wS1 p : W (S p) 1 = W p (W p 2). Proof. reflexivity. Qed.
Local Opaque W.
Lemma l0 n : remc 0 2 n -> remc 3 4 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l1 n : remc 3 4 n -> remc 2 8 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l2 n : remc 2 8 n -> remc 7 16 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l3 n : remc 7 16 n -> remc 18 32 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l4 n : remc 18 32 n -> remc 23 64 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l5 n : remc 23 64 n -> remc 114 128 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l6 n : remc 114 128 n -> remc 151 256 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l7 n : remc 151 256 n -> remc 242 512 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l8 n : remc 242 512 n -> remc 407 512 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma l9 n : remc 407 512 n -> remc 242 512 (W 2 n).
Proof. apply lift2; [lia|lia|unfold period; period_proof]. Qed.
Lemma w32 : remc 7 16 (W 3 2).
Proof.
  rewrite (wstep 2 1), (wstep 2 0), w30.
  apply l2, l1, l0. exists 1. reflexivity.
Qed.
Lemma w37 : remc 242 512 (W 3 7).
Proof.
  rewrite (wstep 2 6),(wstep 2 5),(wstep 2 4),(wstep 2 3),(wstep 2 2).
  apply l7,l6,l5,l4,l3,w32.
Qed.

Definition phase n x :=
  (remc 1 2 n /\ remc 242 512 x) \/ (remc 0 2 n /\ remc 407 512 x).
Lemma w3_phase n : 7<=n -> phase n (W 3 n).
Proof.
  intro Hn. induction Hn as [|n Hn IH].
  - left. split; [exists 3; reflexivity|apply w37].
  - rewrite (wstep 2 n). destruct IH as [[[k Hk] He]|[[k Hk] Ho]].
    + right. split; [exists (k+1); lia|apply l8; assumption].
    + left. split; [exists k; lia|apply l9; assumption].
Qed.
Lemma pass n x y : phase n x -> phase x y -> phase (S n) y.
Proof.
  intros [[[k Hk][a Ha]]|[[k Hk][a Ha]]] [[[w Hw] Hc]|[[w Hw] Hc]]; try lia.
  - right. split; [exists (k+1); lia|assumption].
  - left. split; [exists k; lia|assumption].
Qed.
Lemma next p : (forall n,7<=n -> phase n (W p n)) -> remc 1 2 (W p 2) ->
  7<=W p 2 -> forall n, 1<=n -> phase n (W (S p) n).
Proof.
  intros large [k Hk] Hp n Hn. induction Hn as [|n Hn IH].
  - rewrite wS1. destruct (large _ Hp) as [[[u Hu] He]|[[u Hu] Ho]]; [|lia].
    left. split; [exists 0; reflexivity|exact He].
  - rewrite wstep. eapply pass; [exact IH|]. apply large.
    destruct IH as [[_ [a Ha]]|[_ [a Ha]]]; lia.
Qed.
Theorem phases p : 4<=p -> forall n,1<=n -> phase n (W p n).
Proof.
  intro Hp. induction Hp as [|p Hp IH].
  - apply (next 3 w3_phase); destruct w32 as [k Hk]; [exists (3+8*k)|]; lia.
  - apply (next p); [intros; apply IH; lia| |];
      destruct (IH 2 ltac:(lia)) as [[[k Hk][a Ha]]|[[k Hk][a Ha]]]; try lia.
    exists (203+256*a). lia.
Qed.
Theorem param_K p : 4<=p -> exists a, W p 1 = 2*(121+256*a).
Proof.
  intro Hp. destruct (phases p Hp 1 ltac:(lia)) as [[[k Hk][a Ha]]|[[k Hk][a Ha]]]; [|lia].
  exists a; lia.
Qed.
Theorem param_M p k : 4<=p -> exists a, W p (2*k+2) = 2*(203+256*a)+1.
Proof.
  intro Hp. destruct (phases p Hp (2*k+2) ltac:(lia)) as [[[h Hh][a Ha]]|[[h Hh][a Ha]]]; [lia|].
  exists a; lia.
Qed.
Print Assumptions param_K.
Print Assumptions param_M.
