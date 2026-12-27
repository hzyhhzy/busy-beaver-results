From Beyond Require Export Tail14 Digits.
From Coq Require Import Bool.
Local Opaque W rk rm gain.
Definition offset14 r :=
  if Nat.eqb r 0 then (16+2*rm)%Z else (16+4*rk+2*rk*rm)%Z.
Definition status14 r a y :=
  if Nat.eqb r 4 then state y=Tape.Z
  else exists d, zn d≈(offset14 r + gain*zn a)%Z /\ scene14 d y.

Lemma pad14 q h m a r : 7<=q -> fastk h -> fastm m ->
  (2*zn q)%Z≈(2*zn 7+gain*zn a)%Z -> (r=0 \/ r=2 \/ r=4) ->
  exists y, status14 r a y /\
    fees code14 V2 1 (deck q h (zeros r (crop (S m) nil))) y.
Proof.
  intros Hq Kh [Lm Cm] Cq [->|[-> | -> ]].
  - destruct (zero14 q h (S m) Hq ltac:(lia)) as [s [Ms cost]].
    exists (oddY (S (q+S m)) s nil). split.
    + exists (2*(q+S m)). split.
      * zrew. change (offset14 0) with (16+2*rm)%Z.
        eapply chain with (y:=(2*zn q+2*(zn m+1))%Z);[algebra|].
        eapply chain; [apply sumc; [exact Cq|apply prodc; [apply same|apply sumc; [exact Cm|apply same]]]|].
        change (zn 7) with 7%Z;algebra.
      * exists (q+S m),s. split;[lia|]. split;[reflexivity|auto].
    + apply (pay12 _ 1); [|intros;lia]. exact (pay01 _ _ _ _ cost ltac:(intros;lia)).
  - destruct (two14 q h (S m) Hq Kh) as [p [s [Hp [Cp [Ms cost]]]]].
    exists (oddY (S p) s nil). split.
    + exists (2*p). split.
      * zrew. change (offset14 2) with (16+4*rk+2*rk*rm)%Z.
        eapply chain; [apply prodc; [apply same|exact Cp]|]. zrew.
        eapply chain with (y:=(2*zn q+(2+2*rk*(zn m+2)))%Z);[algebra|].
        eapply chain; [apply sumc; [exact Cq|apply sumc; [apply same|apply prodc;
          [apply same|apply sumc; [exact Cm|apply same]]]]|].
        change (zn 7) with 7%Z;algebra.
      * exists p,s. split;[assumption|]. split;[reflexivity|auto].
    + exact (pay12 _ _ _ _ cost ltac:(intros;lia)).
  - destruct (four14 q h m) as [y [Zy cost]].
    exists y; split; [exact Zy|]. apply (pay12 _ 1); [|intros;lia].
    exact (pay01 _ _ _ _ cost ltac:(intros;lia)).
Qed.

Lemma stage14 a r x : scene14 (6*a+r) x -> r<6 ->
  exists y, status14 r a y /\ fees code14 V3 1 x y.
Proof.
  intros [p [m [Hp [digits0 [Mv ->]]]]] Hr.
  destruct (fresh14 p m Hp) as [k [Kk pre]].
  destruct (sixes a 7 k r (crop (S m) nil) ltac:(lia) Kk) as [q [h [Hq [Cq [Kh moves]]]]].
  destruct (pad14 q h m a r Hq Kh Mv Cq ltac:(lia)) as [y [Ey cost]].
  exists y. split;[assumption|]. apply (pay23 _ (1+(a+1))).
  - rewrite digits0 in pre. thenfee pre. thenfee moves. endfee cost.
  - unfold oddY. rewrite score_y;intros;lia.
Qed.

Fixpoint cert14 n (v:Z) :=
  match n with
  | 0=>false
  | S e=>
    let r:=remainder v 6 in
    if Nat.eqb r 4 then Nat.eqb e 0 else
      cert14 e ((offset14 r+gain*quotient v 6) mod modulus 6 e)%Z
  end.
Lemma replay14 n : n<=9 -> forall v d x,
  cert14 n v=true -> digits 6 n d v -> scene14 d x ->
  exists y, state y=Tape.Z /\ fees code14 V3 n x y.
Proof.
  induction n as [|n IH]; intros Hn v d x ok Dg Sx; [discriminate|].
  destruct (cut 6 n d v ltac:(lia) Dg) as [Hr [a [-> Da]]].
  destruct (stage14 a (remainder v 6) x Sx Hr) as [y [status cost]].
  cbn [cert14] in ok. unfold status14 in status.
  destruct (Nat.eqb (remainder v 6) 4) in ok,status.
  - apply Nat.eqb_eq in ok. subst n. exists y; auto.
  - destruct status as [z [Cz Sy]].
    pose proof (affine 6 n z a (quotient v 6) _ _ ltac:(lia) (divide6 n ltac:(lia)) Da Cz) as Dz.
    destruct (IH ltac:(lia) _ _ _ ok Dz Sy) as [u [Zu post]].
    exists u. split; [assumption|]. thenfee cost. endfee post.
Qed.
Lemma trace14 : cert14 9 20%Z=true.
Proof. vm_compute; reflexivity. Qed.
Theorem delay_run : exists y, state y=Tape.Z /\ fees code14 V3 10 (blank Nn) y.
Proof.
  destruct init14 as [x [Sx cost]].
  assert (Dg:digits 6 9 20 20%Z) by (exists 0%Z;reflexivity).
  destruct (replay14 9 ltac:(lia) 20%Z 20 x trace14 Dg Sx) as [y [Zy post]].
  exists y; split; [assumption|]. thenfee cost. endfee post.
Qed.
Print Assumptions stage14.
Print Assumptions replay14.
Print Assumptions trace14.
Print Assumptions delay_run.
