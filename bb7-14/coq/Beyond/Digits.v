From Beyond Require Export Residues.
Definition modulus (b n:nat) := (zn b ^ zn n)%Z.
Definition digits b n x v := exists k:Z, (zn x=v+modulus b n*k)%Z.
Definition divides b n := exists k:Z, (md=modulus b n*k)%Z.
Definition quotient (v:Z) (b:nat) := (v/zn b)%Z.
Definition remainder (v:Z) (b:nat) := Z.to_nat (v mod zn b).

Lemma modulus_pos b n : 0<b -> (0<modulus b n)%Z.
Proof. intro Hb. unfold modulus. apply Z.pow_pos_nonneg;lia. Qed.
Lemma divide_down b n m : divides b m -> n<=m -> divides b n.
Proof.
  intros [k Hk] Hn. exists ((zn b)^(zn m - zn n)*k)%Z. unfold modulus in *.
  rewrite Z.mul_assoc,<- Z.pow_add_r by lia.
  replace (zn n+(zn m-zn n))%Z with (zn m) by lia. exact Hk.
Qed.
Lemma divide3 n : n<=21 -> divides 3 n.
Proof. intros;apply (divide_down 3 n 21);[exists 256%Z;reflexivity|assumption]. Qed.
Lemma divide6 n : n<=8 -> divides 6 n.
Proof. intros;apply (divide_down 6 n 8);[exists 1594323%Z;reflexivity|assumption]. Qed.

Lemma reduce_digits b n x v k : 0<b -> divides b n ->
  (zn x≈(v+modulus b n*k)%Z) -> digits b n x (v mod modulus b n)%Z.
Proof.
  intros Hb [s Hs][h Hh]. pose proof (modulus_pos b n Hb) as M.
  pose proof (Z.div_mod v (modulus b n) ltac:(lia)) as E.
  exists (v/modulus b n+k+s*h)%Z. rewrite Hh,Hs.
  rewrite !Z.mul_add_distr_l. rewrite Z.mul_assoc.
  transitivity ((modulus b n*(v/modulus b n)+v mod modulus b n)+modulus b n*k+modulus b n*s*h)%Z.
  - rewrite <- E. reflexivity.
  - ring.
Qed.
Lemma initial_digits b n x v : 0<b -> divides b n -> zn x≈v ->
  digits b n x (v mod modulus b n)%Z.
Proof. intros. eapply reduce_digits with (k:=0%Z);[assumption|assumption|].
  rewrite Z.mul_0_r,Z.add_0_r; assumption.
Qed.
Lemma affine b n x a v c d : 0<b -> divides b n -> digits b n a v ->
  zn x≈(c+d*zn a)%Z -> digits b n x ((c+d*v) mod modulus b n)%Z.
Proof.
  intros Hb div [k Hk] Cx. eapply reduce_digits with (k:=(d*k)%Z);[assumption|assumption|].
  eapply chain; [exact Cx|]. rewrite Hk. algebra.
Qed.
Lemma cut b n x v : 0<b -> digits b (S n) x v ->
  remainder v b<b /\ exists a, x=b*a+remainder v b /\ digits b n a (quotient v b).
Proof.
  intros Hb [k Hk]. unfold remainder,quotient.
  pose proof (Z.mod_pos_bound v (zn b) ltac:(lia)) as R.
  pose proof (Z.div_mod v (zn b) ltac:(lia)) as E.
  assert (H3:modulus b (S n)=(zn b*modulus b n)%Z).
  { unfold modulus. rewrite Nat2Z.inj_succ,Z.pow_succ_r by lia. reflexivity. }
  rewrite H3 in Hk. split; [lia|].
  set (q:=(v/zn b+modulus b n*k)%Z).
  assert (Hq:(zn x=zn b*q+v mod zn b)%Z).
  { unfold q. rewrite Z.mul_add_distr_l,Z.mul_assoc. lia. }
  assert (Lq:(0<=q)%Z).
  { destruct (Z_lt_ge_dec q 0);[|lia].
    assert (zn b*q<=zn b*(-1))%Z by (apply Z.mul_le_mono_nonneg_l; lia). lia. }
  exists (Z.to_nat q). split.
  - apply Nat2Z.inj. rewrite Nat2Z.inj_add,Nat2Z.inj_mul,!Z2Nat.id by lia;assumption.
  - exists k. rewrite Z2Nat.id by lia. reflexivity.
Qed.
Print Assumptions affine.
Print Assumptions cut.
