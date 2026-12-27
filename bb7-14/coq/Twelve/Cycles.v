From Twelve Require Export Endpoints.
Local Opaque W.
Definition V := FwN 1.
Definition R2 := FwN 2.
Definition good k := remc 121 256 k.

Lemma payV n x y : fees old Fw n x y ->
  (forall b, 4*score x+64<=b -> n<=b+1) -> fees old V 1 x y.
Proof.
  intros E H. apply fees_one. exact (raise_one old Fw 0 n x y Fw_fast E H).
Qed.

Lemma eat_many j p k z : 5<=p -> good k -> exists a k', good k' /\
  fees old Fw (3*j) (yk p k (pairs j z)) (yk (p+121*j+256*a) k' z).
Proof.
  revert p k. induction j as [|j IH]; intros p k Hp Hk.
  - exists 0,k. split; [assumption|].
    replace (p+121*0+256*0) with p by lia. apply fees_nil.
  - destruct p as [|p]; [lia|]. destruct Hk as [c Hc].
    destruct (param_K p ltac:(lia)) as [h Hh].
    assert (G:good (121+256*h)) by (exists h; reflexivity).
    destruct (IH (S p+k) _ ltac:(lia) G) as [a [k' [G' cost]]].
    exists (c+a),k'. split; [assumption|].
    thenfee (one_mark p k (121+256*h) (pairs j z) Hh).
    replace (S p+121*S j+256*(c+a)) with (S p+k+121*j+256*a) by lia.
    endfee cost. all:fold Nat.add; lia.
Qed.
Lemma finish_many j p k z : 5<=p -> good k -> exists a k', good k' /\
  fees old V 1 (yk p k (pairs j z)) (yk (p+121*j+256*a) k' z).
Proof.
  intros Hp Hk. destruct (eat_many j p k z Hp Hk) as [a [k' [G cost]]].
  exists a,k'. split; [assumption|]. eapply payV; [exact cost|].
  unfold yk. rewrite score_y,score_pairs. intros; lia.
Qed.

(* A batch consumes two pairs. 121*204-1 = 107 + 256*96. *)
Lemma batch p k d : 6<=p -> exists a k', good k' /\
  fees old V 2 (phasein p k (S (S d))) (phasein (p+107+256*a) k' d).
Proof.
  destruct p as [|p]; [lia|]. intro Hp.
  destruct (param_M (S p) k ltac:(lia)) as [m Hm].
  destruct (param_K p ltac:(lia)) as [h Hh].
  assert (G:good (121+256*h)) by (exists h; reflexivity).
  pose proof (prep p k _ _ (pairs d nil) Hm Hh) as pre.
  pose proof (payV _ _ _ pre ltac:(intros; lia)) as c.
  destruct (finish_many (S (203+256*m)) p _ (c0 (pairs d nil)) ltac:(lia) G)
    as [a [k' [G' cost]]].
  exists (96+121*m+a),k'. split; [assumption|].
  thenfee c. replace (S p+107+256*(96+121*m+a)) with (p+121*S (203+256*m)+256*a) by lia.
  endfee cost.
Qed.

Lemma batches n p k r : 6<=p -> good k -> exists a k', good k' /\
  fees old V (2*n) (phasein p k (2*n+r)) (phasein (p+107*n+256*a) k' r).
Proof.
  revert p k. induction n as [|n IH]; intros p k Hp Hk.
  - exists 0,k. split; [assumption|].
    replace (p+107*0+256*0) with p by lia. apply fees_nil.
  - destruct (batch p k (2*n+r) Hp) as [c [k1 [G1 pre]]].
    destruct (IH (p+107+256*c) k1 ltac:(lia) G1) as [a [k2 [G2 cost]]].
    exists (c+a),k2. split; [assumption|].
    replace (2*S n+r) with (S (S (2*n+r))) by lia.
    thenfee pre. replace (p+107*S n+256*(c+a)) with (p+107+256*c+107*n+256*a) by lia.
    endfee cost. all:fold Nat.add; lia.
Qed.
Lemma refill p k s : W 4 1 = 2*s ->
  fees old V 1 (phasein p k 0) (phasein 7 s (p+k)).
Proof.
  intros E. assert (re: fees old Fw 1 (phasein p k 0)
      (xx 4 2 (pairs 3 (c0 (c0 (pairs (p+k) nil)))))).
  { apply scan_fw. eapply pay_scan; [exact (reload p k nil)|].
    unfold phasein,yk. rewrite score_y. intros; nia. }
  apply (payV 3); [|intros; lia].
  thenfee re. endfee (launch 4 s 3 (c0 (pairs (p+k) nil)) E).
Qed.
Lemma pay_round p k n r y :
  fees old V (2*n+1) (phasein p k (2*n+r)) y ->
  fees old R2 1 (phasein p k (2*n+r)) y.
Proof.
  intro E. apply fees_one. refine (raise_one old Fw 1 (2*n+1) _ _ Fw_fast E _).
  unfold phasein,yk. rewrite score_y, count0, score_pairs. intros; lia.
Qed.
Lemma even_round s n : W 4 1 = 2*s -> good s ->
  exists a, fees old R2 1 (phasein 7 s (2*n)) (phasein 7 s (128+107*n+256*a)).
Proof.
  intros E G. destruct (batches n 7 s 0 ltac:(lia) G) as [a [k [[c Hc] pre]]].
  exists (a+c).
  replace (2*n) with (2*n+0) by lia. apply pay_round. thenfee pre.
  replace (128+107*n+256*(a+c)) with (7+107*n+256*a+k) by lia.
  endfee (refill _ _ _ E).
Qed.
Lemma odd_round s n : good s -> exists y, state y = Z /\
  fees old R2 1 (phasein 7 s (2*n+1)) y.
Proof.
  intro G. destruct (batches n 7 s 1 ltac:(lia) G) as [a [k [G' pre]]].
  exists (off (7+107*n+256*a) k). split; [reflexivity|].
  apply pay_round. thenfee pre. apply (payV 1); [|intros; lia].
  apply scan_fw. eapply pay_scan; [apply last_pair|intros; nia].
Qed.
Print Assumptions even_round.
Print Assumptions odd_round.
