From Beyond Require Export Six.
Local Opaque W rk rm gain.

Lemma header z : exists k, fastk k /\
  fees code14 Fw 6 (head14 z) (deck 7 k z).
Proof.
  destruct (wk1 4 ltac:(lia)) as [s [Es Ks]].
  destruct (wm2 7 s ltac:(lia)) as [m [Em Mv]].
  destruct (Wodd 7 m ltac:(lia)) as [k [Ek Kk]].
  exists k. split; [assumption|].
  thenfee (launch true 4 s 3 (c0 (finish3 z)) Es).
  thenfee (after01 7 (2*s+2) (ones 2 z)). rewrite Em.
  unfold deck. rewrite <- Ek. endfee (edge true 7 (2*m+1) z).
Qed.
Lemma final14 p k : 7<=p -> exists m, fastm m /\
  fees code14 Fw 3 (cc p (2*k) (ones 2 nil)) (oddY (S p) m nil).
Proof.
  intro Hp. destruct (Weven p k ltac:(lia)) as [m [Em Mv]].
  exists m. split; [assumption|]. thenfee (edge true p (2*k) nil). rewrite Em.
  pose proof (grow true p (2*m+1) 1 nil) as ret. rewrite (Nat.add_1_r p) in ret.
  replace (2*m+1+2) with (2*m+3) in ret by lia. endfee ret.
Qed.

(* Final zero count modulo six is zero. The same tail with s=3
   occurs in the one-off boot code before the nine stages. *)
Lemma zero14 p k s : 7<=p -> 1<=s -> exists m, fastm m /\
  fees code14 Fw 8 (deck p k (crop s nil)) (oddY (S (p+s)) m nil).
Proof.
  intros Hp Hs.
  destruct (Weven p k ltac:(lia)) as [v [Ev Mv]].
  destruct (Wodd (p+s) v ltac:(lia)) as [h [Eh Kh]].
  destruct (final14 (p+s) h ltac:(lia)) as [m [M0 post]].
  exists m. split; [assumption|].
  assert (hs : fees code14 Fw 2 (deck p k (crop s nil)) (cc p (W p (2*k)) (crop s nil))).
  { destruct s; [lia|]. exact (edge true p (2*k) (c0 (crop s nil))). }
  thenfee hs. rewrite Ev. thenfee (cscan true p (2*v+1) s (finish3 nil)).
  thenfee (edge true (p+s) (2*v+1) (c1 nil)). rewrite Eh. endfee post.
Qed.
Lemma two14 p k s : 7<=p -> fastk k -> exists q m,
  7<=q /\ zn q≈(zn p+1+rk*(zn s+1))%Z /\ fastm m /\
  fees code14 V1 3 (deck p k (zeros 2 (crop s nil))) (oddY (S q) m nil).
Proof.
  intros Hp Kk. destruct (consume true s (p+1) k (finish3 nil) ltac:(lia) Kk)
    as [u [h [Lu [Cu [Kh walk0]]]]].
  destruct (single true u h (ones 2 nil) ltac:(lia) Kh) as [b [Kb one]].
  destruct (final14 (u+h) b ltac:(lia)) as [m [Mv post]].
  exists (u+h),m. split; [lia|]. split.
  - rewrite Nat2Z.inj_add. eapply chain; [apply sumc;[exact Cu|exact (proj2 Kh)]|].
    zrew;algebra.
  - split; [assumption|].
    thenfee (pay01 _ _ _ _ (grow true p (2*k) 1 (crop s nil)) ltac:(intros;lia)).
    thenfee walk0. apply (pay01 _ 6); [|intros;lia]. thenfee one. endfee post.
Qed.
Lemma four14 p k s : exists y, state y=Tape.Z /\
  fees code14 Fw 2 (deck p k (zeros 4 (crop (S s) nil))) y.
Proof.
  exists (CR (ones 3 (ones (2*k+2) (blocks (p+1)))) Tape.Z (c0 (crop s nil))).
  split; [reflexivity|]. thenfee (grow true p (2*k) 1 (zeros 2 (crop (S s) nil))).
  apply scan_fw. eapply pay_scan; [apply i001|intros;nia].
Qed.

Definition scene14 z x := exists p m, 7<=p /\ 2*p=z /\ fastm m /\ x=oddY (S p) m nil.
Lemma init14 : exists y, scene14 20 y /\ fees code14 V3 1 (blank Nn) y.
Proof.
  destruct (header (crop 3 nil)) as [k [Kk h]].
  destruct (zero14 7 k 3 ltac:(lia) ltac:(lia)) as [m [Mv cost]].
  exists (oddY 11 m nil). split.
  - exists 10,m. split;[lia|]. split;[reflexivity|auto].
  - apply (pay23 _ 1); [|intros;lia]. apply (pay12 _ 1); [|intros;lia].
    apply (pay01 _ 15); [|intros;lia].
    assert (pre:fees code14 Fw 1 (blank Nn) (head14 (crop 3 nil))).
    { apply scan_fw. eapply pay_scan; [apply boot14|intros;nia]. }
    thenfee pre. thenfee h. endfee cost.
Qed.

(* Charge the zero run before erasing the prefix of p+1 marks. *)
Lemma fresh14 p m : 7<=p -> exists k, fastk k /\
  fees code14 V2 1 (oddY (S p) m nil) (deck 7 k (zeros (2*p) (crop (S m) nil))).
Proof.
  intro Hp. destruct (header (zeros (2*p) (crop (S m) nil))) as [k [Kk h]].
  exists k. split; [assumption|].
  apply (pay12 _ 1); [|intros;lia]. apply (pay01 _ 7); [|intros;lia].
  assert (pre:fees code14 Fw 1 (oddY (S p) m nil) (head14 (zeros (2*p) (crop (S m) nil)))).
  { apply scan_fw. pose proof (odd14 (S p) m nil ltac:(lia)) as run.
    replace (2*S p-2) with (2*p) in run by lia.
    eapply pay_scan; [exact run|]. unfold oddY;rewrite score_y;intros;nia. }
  thenfee pre. endfee h.
Qed.
Print Assumptions init14.
Print Assumptions fresh14.
Print Assumptions zero14.
Print Assumptions two14.
Print Assumptions four14.
