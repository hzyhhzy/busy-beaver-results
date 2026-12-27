From Higher Require Export Brass.
From Wiki Require Export Scale.

Lemma bands_fast f k : fast 1 f -> fast 1 (bands f k).
Proof.
  intro hf. induction k;[exact hf|].
  intro n. cbn [bands]. pose proof (iter_fast _ 1 (3*n+3) 0 IHk). lia.
Qed.
Lemma bands_start f k : fast 1 f -> 2*k+1 <= bands f k 0.
Proof.
  intro hf. induction k;[apply hf|].
  change (2*S k+1 <= bands f k (bands f k (bands f k 0))).
  pose proof (bands_fast _ k hf (bands f k 0)).
  pose proof (bands_fast _ k hf (bands f k (bands f k 0))). lia.
Qed.
Lemma iter_lower (f g:nat->nat) : (forall x n, x<=n -> g x<=f n) ->
   forall k x n, x<=n -> Nat.iter k g x<=Nat.iter k f n.
Proof.
  intros h k x n hxn. induction k;[exact hxn|].
  change (g (Nat.iter k g x) <= f (Nat.iter k f n)). apply h;assumption.
Qed.
Lemma bands_lower f g : fast 1 f -> (forall x n, x<=n -> g x<=f n) ->
    forall k x n, x<=n -> rise g k x <= bands f k n.
Proof.
  intros hf h k. induction k;[exact h|].
  intros x n hxn. cbn [bands rise].
  replace (3*n+3) with ((x+1)+(3*n+2-x)) by lia. rewrite (iter_cat _ (x+1) (3*n+2-x)).
  apply (iter_lower _ _ IHk). pose proof (iter_fast _ 1 (3*n+2-x) 0 (bands_fast _ k hf)). lia.
Qed.
Lemma bands_step f g : fast 1 f -> (forall x n, x<=n -> g x<=f n) ->
    forall k x, x<=2*k+1 -> rise g k x <= bands f (S k) 0.
Proof.
  intros hf h k x hk.
  change (rise g k x <= bands f k (bands f k (bands f k 0))).
  eapply bands_lower;[exact hf|exact h|].
  pose proof (bands_start _ k hf). pose proof (bands_fast _ k hf (bands f k 0)). lia.
Qed.
Lemma bands_diag f g : fast 1 f -> fast 1 g -> (forall x n, x<=n -> g x<=f n) ->
    forall k x, x<k -> rise g x x <= bands f k 0.
Proof.
  intros hf hg h [|k] x hlt;[lia|].
  eapply Nat.le_trans;[exact (rise_rank g x k x hg ltac:(lia))|].
  apply bands_step;[exact hf|exact h|lia].
Qed.
Lemma b0_fast : fast 1 base0. Proof. unfold fast,base0;intros;lia. Qed.
Lemma b1_fast : fast 1 base1. Proof. unfold fast,base1;intros;lia. Qed.
Lemma b0_lower x n : x<=n -> Fw x<=base0 n.
Proof.
  unfold base0. destruct n;intros h.
  - assert (x=0) by lia. subst x. cbn;lia.
  - pose proof (bands_diag S S succ_fast succ_fast succ_mono (2*S n) x ltac:(lia)).
    unfold Fw,Fin. lia.
Qed.
Lemma b1_lower x n : x<=n -> Fww x<=base1 n.
Proof.
  intro h. unfold base1,Fww,FwN.
  pose proof (bands_diag base0 Fw b0_fast Fw_fast b0_lower (2*n+1) x ltac:(lia)). lia.
Qed.
Lemma low_seed : Fin 3 7 <= base0 2.
Proof.
  unfold base0, Fin.
  eapply Nat.le_trans;[exact (bands_step S S succ_fast succ_mono 3 7 ltac:(lia))|].
  change (bands S 4 0 <= bands S 4 0 + 2 + 1). lia.
Qed.
Lemma high_seed : Fw (Fin 3 7) <= base1 0.
Proof.
  unfold base1.
  change (Fw (Fin 3 7) <= base0 (base0 (base0 0)) + 0 + 1).
  eapply Nat.le_trans;[apply b0_lower;exact low_seed|].
  change (base0 (base0 2) <= base0 (base0 2)+0+1). lia.
Qed.
Local Opaque base0 base1 Fw Fww.
Lemma bound_seed : Fww (Fww (Fw (Fin 3 7))) <= seed.
Proof.
  change (Fww (Fww (Fw (Fin 3 7))) <= base1 (base1 (base1 0))).
  apply b1_lower,b1_lower. exact high_seed.
Qed.
Local Opaque seed.
Theorem seed8 : 8<=seed.
Proof.
  eapply Nat.le_trans;[|exact bound_seed].
  assert (grow : forall g, fast 1 g -> forall x, x<=g x).
  { intros g hg x. specialize (hg x);lia. }
  eapply Nat.le_trans;[|exact (grow _ Fww_fast _)].
  eapply Nat.le_trans;[|exact (grow _ Fww_fast _)].
  eapply Nat.le_trans;[|exact (grow _ Fw_fast _)].
  exact (rise_fast _ 3 succ_fast 7).
Qed.
Theorem lower : rise Fww (2*seed+2) seed <= result.
Proof.
  unfold result. replace (2*seed+3) with (S(2*seed+2)) by lia.
  apply bands_step;[exact b1_fast|exact b1_lower|lia].
Qed.
Lemma twice_step k x : x<=2*k+1 ->
    rise Fww k (rise Fww k x) <= bands base1 (S k) 0.
Proof.
  intro h. change (rise Fww k (rise Fww k x) <=
     bands base1 k (bands base1 k (bands base1 k 0))).
  apply bands_lower;[exact b1_fast|exact b1_lower|].
  apply bands_lower;[exact b1_fast|exact b1_lower|].
  pose proof (bands_start _ k b1_fast). lia.
Qed.
Theorem strong : rise Fww (2*seed+2) (rise Fww (2*seed+2) (4*seed+5)) <= result.
Proof.
  unfold result. replace (2*seed+3) with (S(2*seed+2)) by lia. apply twice_step. lia.
Qed.

(* Lowercase f has x iterations at successors instead of x+1. *)
Lemma below k x y : x<=y -> rank twice k x <= rise Fww k y.
Proof.
  apply below_rank; [intro n;apply below_twice;lia|exact Fww_mono|exact Fww_fast].
Qed.
Theorem wiki_seed : twice (twice (omega (f 3 7))) <= seed.
Proof.
  eapply Nat.le_trans;[|exact bound_seed].
  apply below_twice,below_twice.
  eapply Nat.le_trans;[apply below_omega|].
  apply Fw_mono,below_nat. exact (Nat.le_refl _).
Qed.
Theorem wiki_lower : rank twice (2*seed+2) (rank twice (2*seed+2) (4*seed+5)) <= result.
Proof.
  eapply Nat.le_trans;[|exact strong]. apply below,below. exact (Nat.le_refl _).
Qed.
Theorem third_limit : rank twice seed seed <= result.
Proof.
  eapply Nat.le_trans;[|exact lower].
  eapply Nat.le_trans;[apply below;exact (Nat.le_refl _)|].
  apply rise_rank;[exact Fww_fast|lia].
Qed.
Theorem blank14 :
  runs standard elapsed (blank A) finish14 /\ state finish14=Z /\
  Tape.score finish14=Brass.score /\
  6*rank twice (2*seed+2) (rank twice (2*seed+2) (4*seed+5))+6*seed+20<=Brass.score /\
  Brass.score<=elapsed.
Proof.
  split;[exact normal|]. destruct halt as [hz [he ht]].
  split;[exact hz|]. split;[exact he|]. split;[|exact ht].
  unfold Brass.score. apply Nat.add_le_mono_r, Nat.add_le_mono_r, Nat.mul_le_mono_l.
  exact wiki_lower.
Qed.

Print Assumptions bound_seed.
Print Assumptions seed8.
Print Assumptions lower.
Print Assumptions strong.
Print Assumptions wiki_seed.
Print Assumptions wiki_lower.
Print Assumptions third_limit.
Print Assumptions blank14.
