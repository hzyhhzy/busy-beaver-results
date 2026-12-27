From Higher Require Export Tape Levels Upper.

(* An allowance b covers four times the current number of marks, with 64 to spare.
   In a run of k steps the number of marks increases by at most k.
   We charge four units per step, including the last move to Z. *)
Definition pays (t:TM) (f:nat->nat) x y :=
  exists k, runs t k x y /\ forall b, 4*score x+64 <= b -> b+4*k <= f b.
Definition fees (t:TM) (f:nat->nat) r := pays t (Nat.iter r f).
Lemma increase t f g x y : pays t f x y ->
  (forall b, 4*score x+64 <= b -> f b <= g b) -> pays t g x y.
Proof.
  intros [k [run cost]] bigger. exists k. split; [assumption|].
  intros b Hb. eapply Nat.le_trans; [apply cost|apply bigger]; assumption.
Qed.
Lemma join_fee t f g x y z : mono g -> pays t f x y -> pays t g y z ->
  pays t (fun b => g (f b)) x z.
Proof.
  intros Mg [j [rj cj]] [k [rk ck]]. exists (j+k).
  split; [eapply cat; eassumption|]. intros b Hb. rewrite Nat.mul_add_distr_l, Nat.add_assoc.
  eapply Nat.le_trans; [apply ck|apply Mg; apply cj; assumption].
  pose proof (time_score rj). lia.
Qed.
Lemma fees_nil t f x : fees t f 0 x x.
Proof. exists 0. split; [reflexivity|]. intros. rewrite Nat.add_0_r; reflexivity. Qed.
Lemma fees_one t f x y : pays t f x y -> fees t f 1 x y.
Proof. exact (fun h => h). Qed.
Lemma fees_join t f n m p x y z : mono f ->
  fees t f n x y -> fees t f m y z -> n+m=p -> fees t f p x z.
Proof.
  intros Mf fn fm <-. unfold fees. rewrite Nat.add_comm.
  eapply increase; [exact (join_fee t _ _ _ _ _ (iter_mono _ Mf m) fn fm)|].
  intros; rewrite iter_cat; reflexivity.
Qed.
Lemma fees_last t f n p x y : fees t f n x y -> n=p -> fees t f p x y.
Proof. intros h <-. exact h. Qed.
Lemma fees_more t f n p x y : fast 1 f -> fees t f n x y ->
  (forall b, 4*score x+64 <= b -> n<=p) -> fees t f p x y.
Proof.
  intros Hf fn Le. unfold fees. eapply increase; [exact fn|].
  intros b Hb. apply (iter_rank _ 1); [assumption|apply (Le b); assumption].
Qed.

Lemma quick b : 3 <= b -> b+300*(b+1)*(b+1) <= Fin 3 b.
Proof.
  intro Hb. eapply Nat.le_trans; [|apply Nat.lt_le_incl; apply fin3; exact Hb].
  replace (2*b+10) with (b+b+10) by lia.
  rewrite !Nat.pow_add_r. change (2^10) with 1024.
  pose proof (pow_small b). nia.
Qed.
Lemma pay_scan t k x y : runs t k x y ->
  (forall b, 4*score x+64 <= b -> 4*k <= 300*(b+1)*(b+1)) ->
  pays t (Fin 3) x y.
Proof.
  intros rn short. exists k. split; [assumption|].
  intros b Hb. eapply Nat.le_trans; [apply Nat.add_le_mono_l; apply short; exact Hb|].
  apply quick. lia.
Qed.
Lemma scan_fw t x y : pays t (Fin 3) x y -> fees t Fw 1 x y.
Proof.
  intros hf. apply fees_one. eapply increase; [exact hf|].
  intros b Hb. apply Fin3_Fw. lia.
Qed.

Lemma raise_one t g i n x y : fast 1 g ->
  fees t (rise g i) n x y ->
  (forall b, 4*score x+64 <= b -> n <= b+1) ->
  pays t (rise g (S i)) x y.
Proof.
  intros Fg run L. eapply increase; [exact run|].
  intros b Hb. cbn [rise]. apply (iter_rank _ 1); [apply rise_fast; assumption|auto].
Qed.
Lemma up_level t g i j x y : fast 1 g -> pays t (rise g i) x y ->
  i<=j -> pays t (rise g j) x y.
Proof.
  intros Fg run Le. eapply increase; [exact run|].
  intros; apply rise_rank; auto.
Qed.
Lemma fin_diag t i x y : pays t (Fin i) x y ->
  (forall b, 4*score x+64 <= b -> i <= b) ->
  fees t Fw 1 x y.
Proof.
  intros E rank. apply fees_one. eapply increase; [exact E|]. intros b Hb.
  apply (rise_rank S i b b succ_fast). auto.
Qed.

Tactic Notation "thenfee" uconstr(run) :=
  refine (@fees_join _ _ _ _ _ _ _ _ _ run _ _);
    [first [exact Fw_mono | apply rise_mono; first [exact succ_fast|exact Fw_fast|exact succ_mono|exact Fw_mono]]
    | | try reflexivity].
Tactic Notation "endfee" uconstr(run) :=
  refine (@fees_last _ _ _ _ _ _ run _); try reflexivity.
