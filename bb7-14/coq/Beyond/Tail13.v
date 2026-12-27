From Beyond Require Export Triples.
Local Opaque W rk rm inc13.

Lemma remain2 p k a t : 6<=p -> exists h, fastk h /\
  fees code13 V1 1 (entry13 p k 2 (c0 (box (S a) t))) (yk p h (pairs a (c1 t))).
Proof.
  intro Hp. destruct (wm2 p (S k) ltac:(lia)) as [m [Em Mv]].
  destruct (Wodd p (m+2) ltac:(lia)) as [h [Eh Kh]].
  exists h. split; [assumption|]. apply (pay01 _ 6); [|intros;lia].
  thenfee (skip2 p (2*k+2) (c0 (box (S a) t))).
  replace (2*k+2+2) with (2*S k+2) by lia. rewrite Em.
  pose proof (skip2 p (2*m+1+2) (pairs a (c1 t))) as hs.
  replace (2*m+1+2+2) with (2*(m+2)+1) in hs by lia. rewrite Eh in hs.
  endfee hs.
Qed.
Lemma remain1 p k a t : 6<=p -> exists h, fastk h /\
  fees code13 V1 1 (entry13 p k 1 (c0 (box (S a) t))) (yk (p+1) h (pairs a (c1 t))).
Proof.
  intro Hp. destruct (wm2 p k ltac:(lia)) as [x [Ex Mx]].
  destruct (Wodd p x ltac:(lia)) as [y [Ey Ky]].
  destruct (Weven p y ltac:(lia)) as [m [Em Mm0]].
  destruct (Wodd p m ltac:(lia)) as [h [Eh Kh]].
  exists h. split; [assumption|].
  set (z:=c0 (c0 (pairs a (c1 t)))).
  assert (pre:fees code13 Fw 1 (entry13 p k 1 (c0 (box (S a) t))) (xx p (S (2*k+2)) (ones 4 z))).
  { apply scan_fw. eapply pay_scan; [exact (last13 p (2*k+2) a t)|].
    unfold entry13,yk;rewrite score_y;intros; nia. }
  apply (pay01 _ 9); [|intros;lia].
  thenfee pre. thenfee (call false p (2*k+2) (ones 4 z)). rewrite Ex.
  thenfee (edge false p (2*x+1) (ones 2 z)). rewrite Ey.
  thenfee (edge false p (2*y) (c1 z)). rewrite Em.
  thenfee (edge false p (2*m+1) z). rewrite Eh.
  endfee (grow false p (2*h) 1 (pairs a (c1 t))).
Qed.
Definition bump r := match r with 1=>1 | _=>0 end.
Lemma strip13 p k r a t : 6<=p -> 1<=r<=2 -> exists h, fastk h /\
  fees code13 V1 1 (entry13 p k r (c0 (box (S a) t))) (yk (p+bump r) h (pairs a (c1 t))).
Proof.
  intro Hp. destruct r as [|[|[|r]]]; intro Hr; try lia.
  - apply remain1; exact Hp.
  - unfold bump; rewrite Nat.add_0_r; apply remain2; exact Hp.
Qed.

Lemma drain p k r b t : 6<=p -> 1<=r<=2 -> fastk b -> exists q h,
  6<=q /\ zn q≈(zn p+rk*rk+zn (bump r))%Z /\ fastk h /\
  fees code13 V1 3 (entry13 p k r (c0 (box b t))) (cc q (2*h) t).
Proof.
  intros Hp Hr Kb. destruct b as [|a]; [destruct Kb;lia|].
  destruct (strip13 p k r a t Hp Hr) as [s [Ks pre]].
  destruct (consume false a (p+bump r) s (c1 t) ltac:(lia) Ks) as [q [h [Lq [Cq [Kh walk0]]]]].
  destruct (single false q h t ltac:(lia) Kh) as [v [Kv fin]].
  destruct Kh as [Lh Ch]. exists (q+h),v. split; [lia|]. split.
  - rewrite Nat2Z.inj_add. eapply chain; [apply sumc; [exact Cq|exact Ch]|].
    rewrite Nat2Z.inj_add. refine (chain _ _ _ _ (sumc _ _ _ _ (sumc _ _ _ _ (same _) (prodc _ _ _ _ (same rk) (proj2 Kb))) (same (zn (bump r))))).
    zrew. algebra.
  - split; [assumption|]. thenfee pre. thenfee walk0.
    exact (pay01 _ _ _ _ fin ltac:(intros;lia)).
Qed.


(* Index 3 represents the exceptional initial trailer P^4. The stack
   itself has depth at most 2 on this orbit. *)
Inductive trailer : nat -> Side -> Prop :=
 | bare : trailer 0 nil
 | initial4 : trailer 3 (pairs 4 nil)
 | onebox b : fastk b -> trailer 1 (box b nil)
 | twobox b a : fastk b -> fastk a -> trailer 2 (box b (box a nil)).
Definition plus13 j : Z :=
  match j with 0=>0%Z | 1=>(rk+2)%Z | 3=>4%Z | _=>0%Z end.
Lemma box_nil b : box b nil=pairs (S b+1) (c0 nil).
Proof. rewrite <- pairs_plus. reflexivity. Qed.
Lemma pop13 p k j t : 6<=p -> trailer j t -> j<>2 ->
  exists q, p<=q /\ zn q≈(zn p + plus13 j)%Z /\
    fees code13 V1 1 (cc p (2*k) t) (yk q k nil).
Proof.
  intros Hp stack H2. destruct stack as [| |b Kb|b a Kb Ka]; [| | |contradiction].
  - exists p. split; [lia|]. split; [unfold plus13; algebra|].
    exact (pay01 _ _ _ _ (no_pairs false p (2*k) nil) ltac:(intros;lia)).
  - exists (p+4). split; [lia|]. split; [rewrite Nat2Z.inj_add;apply same|].
    exact (pay01 _ _ _ _ (grow false p (2*k) 4 nil) ltac:(intros;lia)).
  - exists (p+(S b+1)). split; [lia|]. split.
    + rewrite Nat2Z.inj_add. apply sumc; [apply same|]. zrew.
      eapply chain; [apply sumc; [apply sumc; [exact (proj2 Kb)|apply same]|apply same]|].
      unfold plus13; algebra.
    + rewrite box_nil. exact (pay01 _ _ _ _ (grow false p (2*k) (S b+1) nil) ltac:(intros;lia)).
Qed.
Lemma kill13 p k t : 6<=p -> trailer 2 t ->
  exists y, state y=Tape.Z /\ fees code13 V1 1 (cc p (2*k) t) y.
Proof.
  intros Hp Ht. inversion Ht as [| | |b a Kb Ka]; subst.
  destruct (Weven (p+S b) k ltac:(lia)) as [m [Em Mv]].
  destruct (halt13 (p+S b+(S a+1)) m nil) as [y [Zy hy]].
  exists y; split; [assumption|]. apply (pay01 _ 5); [|intros;lia].
  thenfee (cscan false p (2*k) (S b) (c1 (box a nil))).
  thenfee (edge false (p+S b) (2*k) (c0 (pairs a (c1 nil)))).
  change (c1 (c0 (pairs a (c1 nil)))) with (box a nil). rewrite Em,box_nil.
  thenfee (grow false (p+S b) (2*m+1) (S a+1) nil).
  replace (2*m+1+2) with (2*m+3) by lia.
  apply scan_fw. eapply pay_scan; [exact hy|]. rewrite score_y; intros; nia.
Qed.
Lemma stack_up j t b : j<=1 -> trailer j t -> fastk b -> trailer (S j) (box b t).
Proof. intros Hj Ht Kb. destruct Ht; [apply onebox|lia|apply twobox|lia]; assumption. Qed.

Definition scene j d c := exists p k b t,
  6<=p /\ zn p≈(6+rk)%Z /\ fastk k /\ fastk b /\ trailer j t /\ c=start13 p k d b t.
Definition nxt j r := if Nat.eqb r 0 then S j else 0.
Definition bonus j r := if Nat.eqb r 0 then 0%Z else (rk*rk+zn (bump r)+plus13 j)%Z.
Definition ended j r (z:Z) y :=
  if Nat.eqb j 2 then state y=Tape.Z
  else exists d, zn d≈(z-5+bonus j r)%Z /\ scene (nxt j r) d y.
Lemma pad13 j r p k b t : 6<=p -> fastk k -> fastk b -> trailer j t ->
  r<=2 -> (r=0 -> j<=1) ->
  exists y, ended j r (zn p) y /\ fees code13 V1 5 (entry13 p k r (c0 (box b t))) y.
Proof.
  intros Hp Kk Kb St Hr J0. destruct r as [|r].
  - destruct (reset13 p k (box b t) ltac:(lia)) as [q [h [Lq [Cq [Kh cost]]]]].
    specialize (J0 eq_refl). exists (start13 q h (p-5) k (box b t)). split.
    + unfold ended. rewrite (proj2 (Nat.eqb_neq j 2) ltac:(lia)).
      exists (p-5). split.
      * rewrite Nat2Z.inj_sub by lia. unfold bonus;cbn [Nat.eqb]. algebra.
      * exists q,h,k,(box b t). split; [assumption|]. split; [assumption|].
        split; [assumption|]. split; [assumption|]. split; [apply stack_up;assumption|reflexivity].
    + eapply fees_more; [exact (rise_fast _ 1 Fw_fast)|exact cost|intros;lia].
  - destruct (drain p k (S r) b t Hp ltac:(lia) Kb) as [q [h [Lq [Cq [Kh C]]]]].
    unfold ended. destruct (Nat.eqb_spec j 2) as [->|Ne].
    + destruct (kill13 q h t Lq St) as [y [Zy cost]].
      exists y; split; [assumption|].
      eapply fees_more with (n:=4); [exact (rise_fast _ 1 Fw_fast)| |intros;lia].
      thenfee C. endfee cost.
    + destruct (pop13 q h j t Lq St Ne) as [s [Ls [Cs pop]]].
      destruct (reset13 s h nil ltac:(lia)) as [v [u [Lv [Cv [Ku cost]]]]].
      exists (start13 v u (s-5) h nil). split.
      * exists (s-5). split.
        -- rewrite Nat2Z.inj_sub by lia. unfold bonus;cbn [Nat.eqb].
           eapply chain; [apply diffc; [exact Cs|apply same]|].
           eapply chain; [apply diffc; [apply sumc; [exact Cq|apply same]|apply same]|algebra].
        -- exists v,u,h,nil. split; [assumption|]. split; [assumption|].
           split; [assumption|]. split; [assumption|]. split; [apply bare|reflexivity].
      * thenfee C. thenfee pop. endfee cost.
Qed.
Print Assumptions kill13.
Print Assumptions pad13.
