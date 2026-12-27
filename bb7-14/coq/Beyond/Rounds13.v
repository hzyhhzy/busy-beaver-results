From Beyond Require Export Tail13 Digits.
From Coq Require Import Bool.
Local Opaque W rk rm inc13.

Definition intercept j r := (1+rk+bonus j r)%Z.
Lemma stage13 j a r x : scene j (3*a+r) x -> r<=2 -> (r=0 -> j<=1) ->
  exists y, fees code13 V2 1 x y /\
    (if Nat.eqb j 2 then state y=Tape.Z else exists d,
      zn d≈(intercept j r+inc13*zn a)%Z /\ scene (nxt j r) d y).
Proof.
  intros [p [k [b [t [Hp [Cp [Kk [Kb [St ->]]]]]]]]] Hr H0.
  destruct (triples a p k r (c0 (box b t)) Hp Kk) as [q [h [Lq [Cq [Kh pre]]]]].
  destruct (pad13 j r q h b t ltac:(lia) Kh Kb St Hr H0) as [y [status cost]].
  exists y. split.
  - apply (pay12 _ (2*a+5)).
    + thenfee pre. endfee cost.
    + unfold start13,entry13,yk; rewrite score_y,count0,score_pairs. intros;lia.
  - unfold ended in status. destruct (Nat.eqb j 2); [exact status|].
    destruct status as [d [Cd Sd]]. exists d. split; [|assumption].
    eapply chain; [exact Cd|].
    eapply chain; [apply sumc; [apply diffc; [exact Cq|apply same]|apply same]|].
    eapply chain; [apply sumc; [apply diffc; [apply sumc; [exact Cp|apply same]|apply same]|apply same]|].
    unfold intercept; algebra.
Qed.

(* Run a finite certificate on residues only. Check stack legality,
   exact round count, and that the terminal stack is the doubleton. *)
Fixpoint cert13 n j (v:Z) : bool :=
  match n with
  | 0=>false
  | S e=>
     let r:=remainder v 3 in
     (negb (Nat.eqb r 0) || Nat.leb j 1) &&
     (if Nat.eqb j 2 then Nat.eqb e 0 else
      cert13 e (nxt j r) ((intercept j r+inc13*quotient v 3) mod modulus 3 e)%Z)
  end.

Lemma replay13 n : n<=21 -> forall j v d x,
  cert13 n j v=true -> digits 3 n d v -> scene j d x ->
  exists y, state y=Tape.Z /\ fees code13 V2 n x y.
Proof.
  induction n as [|n IH]; intros Hn j v d x ok Dg Sx; [discriminate|].
  destruct (cut 3 n d v ltac:(lia) Dg) as [Hr [a [-> Da]]].
  cbn [cert13] in ok. apply andb_true_iff in ok. destruct ok as [legal rest].
  assert (H0:remainder v 3=0 -> j<=1).
  { intro H. rewrite H in legal. exact (proj1 (Nat.leb_le _ _) legal). }
  destruct (stage13 j a (remainder v 3) x Sx ltac:(lia) H0) as [y [cost status]].
  destruct (Nat.eqb j 2) in rest,status.
  - apply Nat.eqb_eq in rest. subst n. exists y; auto.
  - destruct status as [z [Cz Sy]].
    pose proof (affine 3 n z a (quotient v 3) _ _ ltac:(lia) (divide3 n ltac:(lia)) Da Cz) as Dz.
    destruct (IH ltac:(lia) _ _ _ _ rest Dz Sy) as [u [Zu post]].
    exists u. split; [assumption|]. thenfee cost. endfee post.
Qed.
Definition seed13 := ((1+rk) mod modulus 3 21)%Z.
Lemma trace13 : cert13 21 3 seed13=true.
Proof. vm_compute; reflexivity. Qed.

Lemma start_stack : exists d y,
  digits 3 21 d seed13 /\ scene 3 d y /\ fees code13 V2 1 (blank F) y.
Proof.
  destruct (from13 (c0 (pairs 4 nil))) as [p [k [Hp [Cp [Kk step]]]]].
  destruct (reset13 p k (pairs 4 nil) ltac:(lia)) as [q [h [Hq [Cq [Kh cost]]]]].
  exists (p-5),(start13 q h (p-5) k (pairs 4 nil)). split.
  - unfold seed13. apply initial_digits; [lia|apply divide3;lia|].
    rewrite Nat2Z.inj_sub by lia. eapply chain; [apply diffc; [exact Cp|apply same]|zrew;algebra].
  - split.
    + exists q,h,k,(pairs 4 nil).
      split; [assumption|]. split; [assumption|]. split; [assumption|].
      split; [assumption|]. split; [apply initial4|reflexivity].
    + apply (pay12 _ 2); [|intros;lia].
      assert (pre:fees code13 V1 1 (blank F) (yk p k (c0 (c0 (pairs 4 nil))))).
      { apply (pay01 _ 6); [|intros;lia].
        assert (boot:fees code13 Fw 1 (blank F) (launch13 (c0 (pairs 4 nil)))).
        { apply scan_fw. eapply pay_scan; [apply boot13|intros;nia]. }
        thenfee boot. endfee step. }
      thenfee pre. endfee cost.
Qed.
Theorem stack_run : exists y, state y=Tape.Z /\ fees code13 V2 22 (blank F) y.
Proof.
  destruct start_stack as [d [x [Dg [Sx cost]]]].
  destruct (replay13 21 ltac:(lia) 3 seed13 d x trace13 Dg Sx) as [y [Zy post]].
  exists y; split; [assumption|]. thenfee cost. endfee post.
Qed.
Print Assumptions replay13.
Print Assumptions trace13.
Print Assumptions stack_run.
