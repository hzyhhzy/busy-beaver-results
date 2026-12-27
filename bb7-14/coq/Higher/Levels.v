From Higher Require Export Tape.

(* The comparison hierarchy. Only two finite successor chains and their
   diagonals are used, so no assumption about ordinal notations is needed. *)
Fixpoint rise (g:nat->nat) (i x:nat) :=
  match i with
  | 0 => g x
  | S j => Nat.iter (x+1) (rise g j) x
  end.
Definition Fin := rise S.
Definition Fw x := Fin x x.
Definition FwN := rise Fw.
Definition Fww x := FwN x x.
Definition Fww1 x := Nat.iter (x+1) Fww x.

(* Exact functions of the odd and even instructions, respectively. *)
Fixpoint tower (f:nat->nat) (i n:nat) :=
  match i with
  | 0 => f n
  | S j => Nat.iter (n+2) (tower f j) 0
  end.
Definition add2 n := n+2.
Definition Odd := tower add2.
Definition baseE n := Odd n 0+n+2.
Definition Even := tower baseE.
Definition Gfun s := Even s 0+s+2.

Lemma iter_cat (f:nat->nat) n m x :
  Nat.iter (n+m) f x = Nat.iter n f (Nat.iter m f x).
Proof. induction n; [reflexivity|]. change (f (Nat.iter (n+m) f x) = f (Nat.iter n f (Nat.iter m f x))). now rewrite IHn. Qed.
Lemma iter_shift {T:Type} (f:T->T) k x :
  Nat.iter k f (f x) = f (Nat.iter k f x).
Proof. induction k; [reflexivity|]. change (f (Nat.iter k f (f x)) = f (f (Nat.iter k f x))). now rewrite IHk. Qed.
Definition fast (a:nat) (f:nat->nat) := forall n, n+a <= f n.
Lemma iter_fast f a k x : fast a f -> x+k*a <= Nat.iter k f x.
Proof.
  intros Hf. induction k; [cbn; lia|]. change (x+S k*a <= f (Nat.iter k f x)).
  specialize (Hf (Nat.iter k f x)). lia.
Qed.
Lemma iter_rank f a m k x : fast a f -> m <= k ->
  Nat.iter m f x <= Nat.iter k f x.
Proof.
  intros Hf Hmk. replace k with (k-m+m) by lia.
  rewrite iter_cat. pose proof (iter_fast f a (k-m) (Nat.iter m f x) Hf).
  eapply Nat.le_trans; [apply Nat.le_add_r|exact H].
Qed.
Lemma rise_fast g i : fast 1 g -> fast 1 (rise g i).
Proof.
  intros Hg. induction i; [exact Hg|].
  intros n. cbn [rise]. pose proof (iter_fast _ _ (n+1) n IHi). lia.
Qed.
Lemma rise_rank g x y n : fast 1 g -> x <= y -> rise g x n <= rise g y n.
Proof.
  intros Hg Hxy. induction Hxy; [lia|].
  cbn [rise]. eapply Nat.le_trans; [exact IHHxy|].
  replace (rise g m n) with (Nat.iter 1 (rise g m) n) at 1 by reflexivity.
  apply (iter_rank _ 1); [apply rise_fast; assumption|lia].
Qed.
Lemma succ_fast : fast 1 S. Proof. intros n; lia. Qed.
Lemma Fw_fast : fast 1 Fw. Proof. intros x; apply rise_fast; exact succ_fast. Qed.
Lemma Fww_fast : fast 1 Fww. Proof. intros x; apply rise_fast; exact Fw_fast. Qed.
Lemma tower_fast f i : fast 2 f -> fast 2 (tower f i).
Proof.
  intros Hf. induction i; [exact Hf|].
  intros n. cbn [tower]. pose proof (iter_fast _ _ (n+2) 0 IHi). lia.
Qed.
Lemma tower_start f i : fast 2 f -> 2*i+2 <= tower f i 0.
Proof.
  intros Hf. induction i; [apply Hf|].
  change (2*S i+2 <= tower f i (tower f i 0)).
  pose proof (tower_fast _ i Hf (tower f i 0)). lia.
Qed.

Definition dominates a (f g:nat->nat) :=
  forall x v, 2*x+a <= v -> 2*g x+a <= f v.
Lemma iter_dom a f g : dominates a f g -> forall k, dominates a (Nat.iter k f) (Nat.iter k g).
Proof.
  intros Hd k. induction k; intros x v Hv; [assumption|].
  apply Hd. apply IHk. assumption.
Qed.
Lemma tower_dom f g : fast 2 f -> dominates 0 f g -> forall i,
  dominates 0 (tower f i) (rise g i).
Proof.
  intros Hf Hd i. induction i; [assumption|].
  intros x v Hv. cbn [tower rise].
  replace (v+2) with ((x+1)+(v-x+1)) by lia. rewrite (iter_cat _ (x+1) (v-x+1)).
  apply (iter_dom _ _ _ IHi (x+1)).
  pose proof (iter_fast _ _ (v-x+1) 0 (tower_fast _ i Hf)). lia.
Qed.
Lemma tower_diag f g : fast 2 f -> fast 1 g -> dominates 0 f g ->
  forall x i n, x < i -> 2*rise g x x <= tower f i n.
Proof.
  intros Hf Hg Hd x [|i] n Hix; [lia|].
  cbn [tower]. rewrite iter_cat.
  pose proof (iter_fast _ _ n (Nat.iter 2 (tower f i) 0) (tower_fast _ i Hf)).
  change (tower f i (tower f i 0)+n*2 <= Nat.iter n (tower f i) (tower f i (tower f i 0))) in H.
  pose proof (tower_start _ i Hf).
  pose proof (tower_dom _ _ Hf Hd i x (tower f i 0) ltac:(lia)).
  pose proof (rise_rank g x i x Hg ltac:(lia)).
  change (2*rise g x x <= Nat.iter n (tower f i) (tower f i (tower f i 0))). lia.
Qed.

Lemma odd_base_fast : fast 2 add2. Proof. intros n; reflexivity. Qed.
Lemma odd_base_dom : dominates 0 add2 S. Proof. unfold dominates, add2. intros; lia. Qed.
Lemma odd_fast i : fast 2 (Odd i).
Proof. apply tower_fast; exact odd_base_fast. Qed.
Lemma odd_start i : 2*i+2 <= Odd i 0.
Proof. apply tower_start; exact odd_base_fast. Qed.
Lemma odd_diag x i n : x < i -> 2*Fw x <= Odd i n.
Proof. apply tower_diag; [exact odd_base_fast|exact succ_fast|exact odd_base_dom]. Qed.
Lemma odd_grow x m n : 2 <= x -> 2*x <= m -> 2*Fw x <= Odd (m-1) n.
Proof. intros Hx Hm. apply odd_diag. lia. Qed.
Lemma even_base_fast : fast 2 baseE. Proof. unfold fast,baseE. intros; lia. Qed.
Lemma even_base_dom : dominates 0 baseE Fw.
Proof.
  intros x v Hv. unfold baseE. destruct v.
  - assert (x=0) by lia. subst x. cbn. lia.
  - pose proof (odd_diag x (S v) 0 ltac:(lia)). lia.
Qed.
Lemma even_fast i : fast 2 (Even i).
Proof. apply tower_fast; exact even_base_fast. Qed.
Lemma even_dom i : dominates 0 (Even i) (FwN i).
Proof. apply tower_dom; [exact even_base_fast|exact even_base_dom]. Qed.
Lemma even_diag x i n : x < i -> 2*Fww x <= Even i n.
Proof. apply tower_diag; [exact even_base_fast|exact Fw_fast|exact even_base_dom]. Qed.
Lemma primary_lower x : 2*Fww x <= Even x (2*x).
Proof. pose proof (even_dom x x (2*x) ltac:(lia)). unfold Fww. lia. Qed.
Lemma Gdom : dominates 1 Gfun Fww.
Proof.
  intros x v Hv. unfold Gfun.
  pose proof (even_diag x v 0 ltac:(lia)). lia.
Qed.
Lemma Gfast : fast 1 Gfun. Proof. unfold fast,Gfun. intros. lia. Qed.
Lemma even_lower x : 2*Fww1 x+1 <= Nat.iter (x+1) Gfun (2*x+1).
Proof. apply (iter_dom _ _ _ Gdom (x+1)); lia. Qed.
Print Assumptions primary_lower.
Print Assumptions even_lower.
Print Assumptions odd_grow.
