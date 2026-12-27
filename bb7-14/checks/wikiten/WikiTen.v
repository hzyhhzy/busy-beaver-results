From Clock Require Import Extra.
From Cross Require Import Conventions.
From Clock Require Import LiftStandings Direct.
From Clock Require StampRun Crown Peak RateSum RateTop.
From Four Require Import Growth4.
Set Default Goal Selector "!".
Open Scope nat_scope.
Local Opaque Nat.iter omega fin_fgh.

(* Lowercase f of the Champions page, expressed with the existing functions.
   omega = f_omega and diagonal = f_(omega+1). *)
Definition threshold := Nat.iter 5 diagonal (wide_seed D2).

Lemma rise_diagonal : steep diagonal.
Proof. intros z Z. unfold diagonal. pose proof (it_up _ omega_steep z z Z). lia. Qed.
Lemma twoD : 2<=D2.
Proof. unfold D2. apply diag_min,diag_min;lia. Qed.
Lemma threshold_mono x : D2<=x -> threshold<=Nat.iter 5 diagonal (wide_seed x).
Proof.
 intro H. unfold threshold,wide_seed.
 apply it_base;[apply rise_diagonal|exact diagonal_up| |].
 - pose proof twoD. pose proof (it_up _ omega_steep 568 D2 twoD). lia.
 - apply it_base;[exact omega_steep|exact omega_mono|exact twoD|assumption].
Qed.
Lemma double7 : 4*D7<=threshold.
Proof.
 assert (FD: Nat.iter 5 diagonal D2=D7).
 { rewrite !its,it0. unfold D7,D6,D5,D4,D3;reflexivity. }
 rewrite <-FD. unfold threshold. apply fourfold_series;[exact twoD|].
 unfold wide_seed. eapply Nat.le_trans;[apply fourfold_cost;exact twoD|].
 apply monotone_steps;[apply omega_steep|apply omega_mono|exact twoD|lia|lia].
Qed.

Lemma budget a b k t : 100<=a -> 4*a<=b -> 2*k<=b -> 2<=t ->
   t<Nat.iter 6 omega (diagonal a) -> Nat.iter k omega t<=diagonal b.
Proof.
 intros A B K T L. eapply Nat.le_trans.
 - apply (it_base _ omega_steep omega_mono k t _ T (Nat.lt_le_incl _ _ L)).
 - unfold diagonal. rewrite <-!itplus.
   apply monotone_steps;[apply omega_steep|apply omega_mono|lia|lia|lia].
Qed.
Lemma more x t : batchBound<=x -> D2<=x -> 2<=t -> t<old_bound x ->
  forall k, 2*k<=threshold -> Nat.iter k omega t<=Nat.iter 6 diagonal (wide_seed x).
Proof.
 intros X U T Old k K. pose proof batchMin.
 destruct (ledgers x ltac:(lia)) as [L V].
 pose proof (stack_high 5 (old_span x) ltac:(lia)) as A.
 pose proof (fourfold_series 5 (old_span x) (wide_seed x) ltac:(lia) V) as B.
 pose proof (threshold_mono x U) as M.
 unfold old_bound,money in Old. rewrite (its diagonal 5) in Old |- *.
 apply budget with (a:=Nat.iter 5 diagonal (old_span x)); [lia|exact B|lia|assumption|exact Old].
Qed.
Lemma plain x : D2<=x -> diagonal threshold<=Nat.iter 6 diagonal (wide_seed x).
Proof.
 intro H. rewrite (its diagonal 5). apply diagonal_up;[|exact (threshold_mono x H)].
 unfold threshold,wide_seed. pose proof twoD.
 pose proof (it_up _ omega_steep 568 D2 twoD).
 pose proof (stack_high 5 (Nat.iter 568 omega D2) ltac:(lia)). lia.
Qed.

Lemma two8 : 2<=D8.
Proof. unfold D8,D7,D6,D5,D4,D3. do 6 apply diag_min. exact twoD. Qed.

Local Opaque diagonal threshold D7 D8.
Lemma new_bound t s a z :
  run_Z b19027 t s -> run_Z extra4103 a z -> 2<=t ->
  diagonal threshold<z /\ (forall k, 2*k<=threshold -> Nat.iter k omega t<z).
Proof.
 intros R Q T.
 destruct (program_pair checked_both high_crossing) as
   (x & t' & s' & B & L & R' & O & a' & z' & Q' & U & V).
 destruct (unique_counts _ _ _ _ _ R R') as [E _].
 destruct (unique_counts _ _ _ _ _ Q Q') as [_ F]. subst t' z'.
 split.
 - exact (Nat.le_lt_trans _ _ _ (plain x L) U).
 - intros k K. apply Nat.le_lt_trans with (Nat.iter 6 diagonal (wide_seed x)).
   + exact (more x t B L T O k K).
   + assumption.
Qed.
Print Assumptions double7.

Theorem ten :
 exists t s a z u,
   run_Z b19027 t s /\ run_Z extra4103 a z /\ run_Z Crown.highest u (z+7) /\
   D8<s /\ s<t /\ t<z /\ z<a /\ z+7<u /\
   4*D7<=threshold /\ diagonal threshold<z /\
   (forall k, 2*k<=threshold -> Nat.iter k omega t<z) /\
   7*a+3121+180*(D7*12427)<=6*u.
Proof.
 destruct RateTop.ten as (t & d & g & x & s & a & z & u & R & P & A & B &
                           S0x & S1x & S2x & S3x & G & I & L & C & H & Z & Q & J & Y & U & K & F).
 pose proof two8 as T.
 destruct (new_bound _ _ _ _ R Q ltac:(lia)) as [N M].
 exists t,s,a,z,u. split;[exact R|]. split;[exact Q|]. split;[exact U|].
 split;[exact S0x|]. split;[exact S1x|]. split;[lia|]. split;[exact Z|].
 split;[lia|]. split;[exact double7|]. split;[exact N|].
 split;[exact M|exact F].
Qed.
Print D2.
Print wide_seed.
Print threshold.
Print diagonal.
Print omega.
Print fin_fgh.
Check ten.
Print Assumptions ten.
