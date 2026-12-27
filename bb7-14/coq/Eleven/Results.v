From Eleven Require Export Finish.

(* Both observables are tied to one unique halting run on an all-zero tape. *)
Definition achieves (M:TM) (t s:nat) :=
    (exists e, runs M t (blank A) e /\ state e=Z /\ score e=s) /\
    (forall n d, runs M n (blank A) d -> state d=Z -> n=t /\ score d=s).
Lemma reached M t e : runs M t (blank A) e -> state e=Z ->
     achieves M t (score e).
Proof.
  intros Ht Hz. split;[exists e;auto|].
  intros n d Hn Hd.
  assert (n=t) by (eapply exact_halt; eauto). subst n.
  split; [reflexivity|]. unfold runs in Ht,Hn. congruence.
Qed.
Lemma public_old : exists t s, achieves listed t s /\ s<=t /\
    64+4*t<=bound 2579.
Proof.
  destruct old_upper as [t [e [run [hz high]]]].
  exists t,(score e). split; [apply reached;assumption|].
  split; [exact (time_score run)|assumption].
Qed.
Lemma new_run h : achieves (ember h) total_time payout.
Proof.
  pose proof (reached _ _ _ (run_ember h) (at_z h)) as E. rewrite mass in E. exact E.
Qed.
Lemma min_value : 4*V1 (bound boost)+8<=payout.
Proof. pose proof (new_floor true) as H. rewrite mass in H. exact H. Qed.
Lemma enough_time : payout<total_time.
Proof. pose proof (coins_lt_clock true) as H. rewrite mass in H. exact H. Qed.
Lemma strong : fast 1 V1.
Proof. exact (rise_fast Fw 1 Fw_fast). Qed.
Local Opaque V1 V2 bound boost payout total_time.
Lemma gain t : 64+4*t<=bound 2579 ->
     4*V1 (64+4*t)+8<=payout.
Proof.
  intro Lt. eapply Nat.le_trans;[|exact min_value].
  apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l. apply m1.
  exact (Nat.le_trans _ _ _ Lt more_fuel).
Qed.
Lemma beats t : 4*V1 (64+4*t)+8<=payout -> t<payout.
Proof. intro H. pose proof (strong (64+4*t)). lia. Qed.

Theorem eleven : exists t s,
  achieves listed t s /\ achieves emberG total_time payout /\
  achieves emberJ total_time payout /\
  s<=t /\ 64+4*t<=bound 2579 /\ bound 2579<=bound boost /\
  4*V1 (bound boost)+8<=payout /\
  4*V1 (64+4*t)+8<=payout /\ t<payout /\ payout<total_time.
Proof.
  destruct public_old as [t [s [E [D C]]]]. exists t,s.
  split;[exact E|]. split;[exact (new_run false)|]. split;[exact (new_run true)|].
  split;[exact D|]. split;[exact C|]. split;[exact more_fuel|].
  split;[exact min_value|]. split;[exact (gain _ C)|].
  split;[exact (beats _ (gain _ C))|exact enough_time].
Qed.
Check eleven.
Print Assumptions gain.
Print Assumptions eleven.
