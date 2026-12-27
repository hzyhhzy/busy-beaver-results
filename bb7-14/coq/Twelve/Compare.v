From Twelve Require Export Budget.
From Higher Require Export Surge.

(* The actual stopping times and actual numbers of marks, from blank
   tapes. No external oracle or previously asserted record is assumed. *)
Definition achieves (t:TM) k s :=
  exists y, runs t k (blank A) y /\ state y=Z /\ score y=s.
Lemma exact_result t k s k' s' :
  achieves t k s -> achieves t k' s' -> k=k' /\ s=s'.
Proof.
  intros [y [Ey [Hy Sy]]] [z [Ez [Hz Sz]]].
  pose proof (exact_halt Ey Hy Ez Hz) as E. subst k'.
  unfold runs in Ey, Ez. split; congruence.
Qed.

Theorem twelve : exists t s,
  achieves reference t s /\
  achieves surgeRN (total 0) (result 0) /\
  achieves surgeN (total 1) (result 1) /\
  s <= t /\ t < Nat.iter 9 R2 64 /\ Nat.iter 9 R2 64 <= Fww 64 /\
  Fww 64 <= Fww (2^24) /\ Fww (2^24) < result 0 /\
  result 0 < result 1 /\ result 0 < total 0 /\ result 1 < total 1 /\
  total 0 < total 1.
Proof.
  destruct reference_bound as [t [y [r [z [s [less [up diag]]]]]]].
  exists t,(score y). split; [exists y; auto|].
  split; [exact surge_right|]. split; [exact surge_left|].
  split; [exact s|].
  split; [exact (Nat.lt_le_trans _ _ _ less up)|].
  split; [exact diag|].
  split; [exact (Fww_mono _ _ (first64 _ (Nat.le_refl _)))|].
  split; [exact (surge_bound false _ (Nat.le_refl _))|].
  split; [exact (proj1 surge_stronger)|].
  split; [exact (size 0)|]. split; [exact (size 1)|exact (proj2 surge_stronger)].
Qed.
Theorem strict : forall t s, achieves reference t s ->
  s <= t /\ t < result 0 /\ t < total 0 /\ t < result 1 /\ t < total 1.
Proof.
  intros t s old0. destruct twelve as [a [b [old1 [_ [_ [e [f [g [h [i [j [k [l m]]]]]]]]]]]]].
  destruct (exact_result _ _ _ _ _ old1 old0) as [-> ->].
  pose proof (Nat.lt_le_trans _ _ _ (Nat.lt_le_trans _ _ _ f g) h) as ltq.
  pose proof (Nat.lt_trans _ _ _ ltq i) as lt0.
  pose proof (Nat.lt_trans _ _ _ lt0 j) as lt1.
  split; [exact e|]. split; [exact lt0|].
  split; [exact (Nat.lt_trans _ _ _ lt0 k)|].
  split; [exact lt1|exact (Nat.lt_trans _ _ _ lt1 l)].
Qed.
Check twelve.
Check strict.
Print Assumptions exact_result.
Print Assumptions twelve.
Print Assumptions strict.
