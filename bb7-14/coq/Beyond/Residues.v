From Beyond Require Export Common.
From Coq Require Export ZArith.
Notation zn := Z.of_nat.

(* The first 14-state digit is known exactly. Eight base-6 digits
   suffice thereafter.  The longer 13-state path uses only ternary. *)
Definition md := 2677850419968%Z.
Definition rk := 1974391667065%Z.
Definition rm := 1006808995787%Z.
Definition cong (x y:Z) := exists k:Z, (x=y+md*k)%Z.
Infix "≈" := cong (at level 70, no associativity).
Section Algebra.
Local Open Scope Z_scope.
Lemma same x : x≈x. Proof. exists 0; ring. Qed.
Lemma turn x y : x≈y -> y≈x.
Proof. intros [k ->]; exists (-k); ring. Qed.
Lemma chain x y z : x≈y -> y≈z -> x≈z.
Proof. intros [a ->] [b ->]. exists (b+a); ring. Qed.
Lemma sumc x a y b : x≈a -> y≈b -> x+y≈a+b.
Proof. intros [k ->][l ->]; exists (k+l); ring. Qed.
Lemma diffc x a y b : x≈a -> y≈b -> x-y≈a-b.
Proof. intros [k ->][l ->]; exists (k-l); ring. Qed.
Lemma prodc x a y b : x≈a -> y≈b -> x*y≈a*b.
Proof. intros [k ->][l ->]; exists (k*b+a*l+md*k*l); ring. Qed.
Lemma combine x y : (exists k, x-y=256*k) -> (exists h, 4*(x-y)=3^21*h) -> x≈y.
Proof.
  intros [k Hk][h Hh]. change (4*(x-y)=10460353203*h) in Hh.
  exists (-901*k+9203884996*h). unfold md; lia.
Qed.
Lemma k_res : 4*rk+5 = 3^21*755. Proof. reflexivity. Qed.
Lemma m_res : 4*rm+7 = 3^21*385. Proof. reflexivity. Qed.
End Algebra.

Lemma w00 p : W (S p) 0=W p 2. Proof. reflexivity. Qed.
Lemma w2big n : n+3<=W 2 n.
Proof. induction n; [cbv; lia|]. rewrite wstep,w1. lia. Qed.
Lemma w3big n : 119<=W 3 n.
Proof.
  induction n; [change (119<=119); lia|].
  rewrite wstep. pose proof (w2big (W 3 n)); lia.
Qed.
Local Opaque W.
Definition mod3 n := exists h:Z, (2*zn n+5=3^21*h)%Z.
Lemma third n : 1<=n -> mod3 (W 3 n).
Proof.
  destruct n; intro Hn; [lia|]. rewrite (wstep 2 n). unfold mod3.
  exists (3^(zn (W 3 n)+3-21))%Z. rewrite w2.
  pose proof (w3big n). rewrite <- Z.pow_add_r by lia. f_equal; lia.
Qed.
Lemma all3 p : 3<=p -> forall n, 1<=n -> mod3 (W p n).
Proof.
  intro Hp; induction Hp as [|p Hp IH]; [exact third|].
  intros n Hn. induction Hn as [|n Hn J].
  - rewrite wS1. apply IH.
    destruct Hp; [pose proof (w3big 2); lia|].
    destruct (phases (S m) ltac:(lia) 2 ltac:(lia)) as [[_ [k Hk]]|[_ [k Hk]]]; lia.
  - rewrite wstep. apply IH.
    destruct (phases (S p) ltac:(lia) n Hn) as [[_ [k Hk]]|[_ [k Hk]]]; lia.
Qed.
Definition fastk n := 2<=n /\ zn n ≈ rk.
Definition fastm n := 2<=n /\ zn n ≈ rm.
Lemma makek x : mod3 x -> remc 242 512 x -> exists k, x=2*k /\ fastk k.
Proof.
  intros [h Hh][a Ha]. exists (121+256*a). split; [lia|].
  split; [lia|]. apply combine.
  - exists (zn a-7712467449)%Z. unfold rk. lia.
  - exists (h-755)%Z. pose proof k_res. rewrite Z.mul_sub_distr_l; lia.
Qed.
Lemma makem x : mod3 x -> remc 407 512 x -> exists m, x=2*m+1 /\ fastm m.
Proof.
  intros [h Hh][a Ha]. exists (203+256*a). split; [lia|].
  split; [lia|]. apply combine.
  - exists (zn a-3932847639)%Z. unfold rm. lia.
  - exists (h-385)%Z. pose proof m_res. rewrite Z.mul_sub_distr_l; lia.
Qed.

Lemma Wodd p n : 4<=p -> exists k, W p (2*n+1)=2*k /\ fastk k.
Proof.
  intro Hp. apply makek; [apply all3;lia|].
  destruct (phases p Hp (2*n+1) ltac:(lia)) as [[_ Hv]|[[k Hk] _]]; [exact Hv|lia].
Qed.
Lemma Weven p n : 5<=p -> exists m, W p (2*n)=2*m+1 /\ fastm m.
Proof.
  intro Hp. apply makem.
  - destruct n; [|apply all3;lia]. destruct p; [lia|].
    rewrite Nat.mul_0_r,w00. apply all3;lia.
  - destruct n.
    + destruct p; [lia|]. rewrite Nat.mul_0_r,w00.
      destruct (phases p ltac:(lia) 2 ltac:(lia)) as [[[k Hk] _]|[_ Hv]]; [lia|exact Hv].
    + destruct (phases p ltac:(lia) (2*S n) ltac:(lia)) as [[[k Hk] _]|[_ Hv]]; [lia|exact Hv].
Qed.
Lemma wk1 p : 4<=p -> exists k, W p 1=2*k /\ fastk k.
Proof. apply (Wodd p 0). Qed.
Lemma wk3 p : 4<=p -> exists k, W p 3=2*k /\ fastk k.
Proof. apply (Wodd p 1). Qed.
Lemma wm0 p : 5<=p -> exists m, W p 0=2*m+1 /\ fastm m.
Proof. apply (Weven p 0). Qed.
Lemma wm2 p n : 5<=p -> exists m, W p (2*n+2)=2*m+1 /\ fastm m.
Proof. replace (2*n+2) with (2*S n) by lia. apply Weven. Qed.
Lemma wkodd k : fastk k -> exists i, k=2*i+1.
Proof.
  intros [_ [v Hv]]. unfold md,rk in Hv.
  exists (Z.to_nat (987195833532+1338925209984*v)). apply Nat2Z.inj.
  rewrite Nat2Z.inj_add,Nat2Z.inj_mul,Z2Nat.id by lia; lia.
Qed.

Ltac zrew :=
  repeat first [rewrite Nat2Z.inj_add|rewrite Nat2Z.inj_mul|rewrite Nat2Z.inj_succ];
  change (zn 0) with 0%Z in *; change (zn 1) with 1%Z in *;
  change (zn 2) with 2%Z in *; change (zn 3) with 3%Z in *;
  change (zn 4) with 4%Z in *; change (zn 5) with 5%Z in *;
  change (zn 6) with 6%Z in *; change (zn 7) with 7%Z in *;
  unfold Z.succ.
Lemma equalc x y : x=y -> x≈y. Proof. intros ->; apply same. Qed.
Ltac algebra := apply equalc; ring.
Print Assumptions Wodd.
Print Assumptions Weven.
Print Assumptions wkodd.
