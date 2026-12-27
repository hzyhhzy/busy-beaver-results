From Cord Require Export Growth.

(* Dominate the old three batches including Coil14's initial width. *)
Local Opaque Weave.Tables.turn Weave.Tables.batch Fww Fw Coil.Tables.phase Coil.Tables.seed.
Lemma prep (t f:nat->nat) a : a+2<=t 7 ->128<=a ->4*t 7+2<=t (t 7) ->
 96+16*Nat.iter 2 t 7<=Nat.iter (2*2) f (f 7) ->
 256+16*a<=Nat.iter 5 f 7.
Proof. intros e h q v. change (96+16*t(t 7)<=Nat.iter 5 f 7) in v. lia. Qed.
Lemma setup : 256+16*Coil.Tables.seed<=rise Fww 1 7.
Proof.
 pose proof (Weave.Bound.turn_iter 2 7 (Fww 7) ltac:(pose proof Weave.Bound.setup;lia)).
 eapply Nat.le_trans;[|exact (iter_rank _ 1 5 (7+1) 7 Fww_fast ltac:(lia))].
 exact (prep _ _ _ Weave.Growth.start_seed Coil.Growth.seed_large (Weave.Growth.four _) H).
Qed.
Lemma paid b n k : 256+16*n<=b -> k<=n+1 ->
  256+16*Nat.iter k Coil.Tables.phase Coil.Tables.seed<=rise Fww 1 b.
Proof.
 intros h u. pose proof (Weave.Growth.lifts k n u).
 pose proof (Weave.Bound.batch_bound _ _ h). lia.
Qed.
Lemma paid_last b n k : 256+16*n<=b -> k<=n+1 ->
  Fww (Nat.iter k Coil.Tables.phase Coil.Tables.seed)<=rise Fww 1 b.
Proof.
 intros h u.
 pose proof (Weave.Bound.turn_iter (S k) 7 b ltac:(lia)).
 pose proof (Weave.Growth.include_old k).
 eapply Nat.le_trans;[|exact (iter_rank _ 1 (S(2*S k)) (b+1) b Fww_fast ltac:(lia))].
 exact (Fww_mono (Nat.iter k Coil.Tables.phase Coil.Tables.seed) (Nat.iter (2*S k) Fww b) ltac:(lia)).
Qed.
Local Opaque rise Coil.Tables.first Coil.Tables.second Coil.Tables.count1
            Coil.Tables.count2 Coil.Tables.count3 Coil.Tables.duration.
Lemma included1 : 256+16*Coil.Tables.first<=Nat.iter 2 (rise Fww 1) 7.
Proof. exact (paid _ _ Coil.Tables.count1 setup ltac:(pose proof Coil.Parity.size1;lia)). Qed.
Lemma included2 : 256+16*Coil.Tables.second<=Nat.iter 3 (rise Fww 1) 7.
Proof. exact (paid _ _ Coil.Tables.count2 included1 ltac:(pose proof Coil.Parity.size2;lia)). Qed.
Lemma included : Coil.Tables.duration<=Nat.iter 4 (rise Fww 1) 7.
Proof.
 eapply Nat.le_trans;[exact Weave.Gap.previous_time|].
 exact (paid_last _ _ Coil.Tables.count3 included2 ltac:(pose proof Coil.Parity.size3;lia)).
Qed.
Lemma twice_room : 2*Nat.iter 3 (rise Fww 1) 7<=Nat.iter 3 (rise Fww 1) (Fw 6).
Proof.
 pose proof (Braid.Bound.next_gain (Nat.iter 2 (rise Fww 1) 7) (Nat.iter 2 (rise Fww 1) (Fw 6))
    ltac:(pose proof Braid.Bound.double;pose proof (iter_fast _ _ 2 7 (rise_fast _ 1 Fww_fast));lia)).
 change (2*rise Fww 1 (Nat.iter 2 (rise Fww 1) 7)<=rise Fww 1 (Nat.iter 2 (rise Fww 1) (Fw 6))). lia.
Qed.
Lemma relative k : k<=Nat.iter 3 (rise Fww 1) 7 ->
 Nat.iter k Fww Coil.Tables.duration<=Nat.iter 4 (rise Fww 1) (Fw 6).
Proof.
 intro h. eapply Nat.le_trans;[exact (iter_mono _ Fww_mono k _ _ included)|].
 exact (Braid.Bound.step k (Nat.iter 3 (rise Fww 1) 7)
        (Nat.iter 3 (rise Fww 1) (Fw 6)) ltac:(pose proof twice_room;lia)).
Qed.
Print Assumptions included.
Print Assumptions relative.
