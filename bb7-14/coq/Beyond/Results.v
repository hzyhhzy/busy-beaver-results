From Twelve Require Import Compare.
From Beyond Require Export Rounds13 Rounds14.

(* Only the two tables named in this theorem receive upper bounds.
   The theorem does not assert an upper bound for BB(13) or BB(14). *)
Lemma public_run t u f start rank n :
  isocode t u f false -> f start=A ->
  (exists y, state y=Tape.Z /\ fees t (FwN rank) n (blank start) y) ->
  exists k s, achieves u k s /\ s<=k /\ 64+4*k<=Nat.iter n (FwN rank) 64.
Proof.
  intros iso Ha [y [Zy [k [r cost]]]]. exists k,(score y). split.
  - exists (translate f false y).
    split.
    + pose proof (trans_run iso r) as Rn.
      change (translate f false (blank start)) with (blank (f start)) in Rn.
      rewrite Ha in Rn. exact Rn.
    + split; [cbn [translate state]; rewrite Zy; exact (tz iso)|apply trans_score].
  - split; [exact (time_score r)|exact (cost 64 (Nat.le_refl _))].
Qed.
Theorem stack13_bound : exists t s, achieves stack13 t s /\ s<=t /\
  64+4*t<=Nat.iter 22 (FwN 2) 64 /\ Nat.iter 22 (FwN 2) 64<=Fww 64.
Proof.
  destruct (public_run _ _ _ F 2 22 code13_ok eq_refl stack_run) as [t [s [run [le bound]]]].
  exists t,s. split;[assumption|]. split;[assumption|]. split;[assumption|].
  apply above_diag;lia.
Qed.
Theorem delay14_bound : exists t s, achieves delay14 t s /\ s<=t /\
  64+4*t<=Nat.iter 10 (FwN 3) 64 /\ Nat.iter 10 (FwN 3) 64<=Fww 64.
Proof.
  destruct (public_run _ _ _ Nn 3 10 code14_ok eq_refl delay_run) as [t [s [run [le bound]]]].
  exists t,s. split;[assumption|]. split;[assumption|]. split;[assumption|].
  apply above_diag;lia.
Qed.

Theorem beyond : exists t12 s12 t13 s13 t14 s14,
  achieves reference t12 s12 /\
  achieves stack13 t13 s13 /\
  achieves delay14 t14 s14 /\
  achieves surgeRN (total 0) (result 0) /\
  achieves surgeN (total 1) (result 1) /\
  s12<=t12 /\ s13<=t13 /\ s14<=t14 /\
  t12<Fww 64 /\ 64+4*t13<=Fww 64 /\ 64+4*t14<=Fww 64 /\
  Fww 64<=Fww (2^24) /\ Fww (2^24)<result 0 /\
  result 0<result 1 /\ result 0<total 0 /\ result 1<total 1 /\ total 0<total 1.
Proof.
  destruct twelve as [a [b [old12 [right12 [left12 [e [f [g tail]]]]]]]].
  destruct stack13_bound as [c [d [old13 [h [u v]]]]].
  destruct delay14_bound as [i [j [old14 [l [m o]]]]].
  exists a,b,c,d,i,j. split;[assumption|]. split;[assumption|]. split;[assumption|].
  split;[assumption|]. split;[assumption|]. split;[assumption|].
  split;[assumption|]. split;[assumption|].
  split;[exact (Nat.lt_le_trans _ _ _ f g)|].
  split;[exact (Nat.le_trans _ _ _ u v)|].
  split;[exact (Nat.le_trans _ _ _ m o)|exact tail].
Qed.
Check beyond.
Print Assumptions stack13_bound.
Print Assumptions delay14_bound.
Print Assumptions beyond.
