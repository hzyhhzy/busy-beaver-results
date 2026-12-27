From Higher Require Import Core.
From Eleven Require Export Bits.

Section Motion.
Variable h:bool.
Local Notation t := (raw h).

Lemma pass_down l r : runs t 2 (CL (c1 (c1 l)) E r) (CR (c0 l) A (c0 r)).
Proof. destruct h,l,r;reflexivity. Qed.
Lemma more_v p n z : runs t (2*n+6) (X (S (S p)) n (V z))
                 (X p 0 (vs (S n) (U (U z)))).
Proof.
  via (after_v h _ _ _). unfold vs,X,U.
  replace (2*S n) with (S (2*n+1)) by lia. last (pass_down (ones p nil) _). all:lia.
Qed.
Lemma more_r p n z : runs t (2*n+6) (X (S (S p)) n (R z))
                 (X p 0 (vs (S n) (R z))).
Proof.
  via (after_r h _ _ _). unfold vs,X,R.
  replace (2*S n) with (2*n+2) by lia. rewrite c0_comm. last (pass_down (ones p nil) _). all:lia.
Qed.

Lemma singleton r : runs t 2 (CL (c1 nil) E r) (CR nil G (c0 r)).
Proof. destruct h,r; reflexivity. Qed.
Lemma one_r n z : runs t (4*n+10) (X 1 n (R z)) (X 0 (add2 n) z).
Proof.
  via (after_r h _ _ _). via (singleton _).
  unfold X,add2. replace (2*(n+2)) with (S (S (2*n+2))) by lia.
  last (gscan h (S (2*n+2)) nil z). all:lia.
Qed.
Lemma spill k z : runs t (2*(2*k)+7) (CR (ones (S (2*k)) nil) A (c1 z))
                         (X 1 (S k) z).
Proof.
  via (au h _ _). replace (S (2*k)) with (2*k+1) by lia.
  rewrite <- ones_cat. via (dscan h k _ _).
  assert (run:runs t 2 (CL (ones 1 nil) D (zeros (2*k) (c1 z)))
                       (CL nil D (zeros (S (S (2*k))) (c1 z)))).
  { cbn [zeros]. destruct h; reflexivity. }
  via run. unfold X. replace (2*S k) with (S (S (2*k))) by lia.
  last (dturn h (S (S (2*k))) nil z). all:lia.
Qed.
Lemma one_v n z : runs t (8*n+20) (X 1 n (V z)) (X 1 (add2 n) z).
Proof.
  via (after_v h _ _ _). via (singleton _).
  via (gscan h (S (2*n+1)) nil (c1 z)).
  replace (S (S (2*n+1))) with (S (2*(S n))) by lia.
  unfold add2. replace (n+2) with (S (S n)) by lia.
  last (spill (S n) z). all:lia.
Qed.

(* E -> J -> K -> E.  Scanning groups of three leaves the two
   instructions at the far end available for separate endpoints. *)
Lemma three k l z : runs t (3*k) (CR l E (zeros (3*k) z))
                                  (CR (ones (3*k) l) E z).
Proof.
  revert l. induction k as [|k IH]; intro l; [reflexivity|].
  replace (3*S k) with (S (S (S (3*k)))) by lia.
  assert (run:runs t 3 (CR l E (zeros (S (S (S (3*k)))) z))
                        (CR (c1 (c1 (c1 l))) E (zeros (3*k) z))).
  { cbn [zeros]. destruct h,(zeros (3*k) z); reflexivity. }
  via run. specialize (IH (c1 (c1 (c1 l)))).
  rewrite !c1_comm in IH. last IH. all:lia.
Qed.
Lemma zero_enter l : CR nil E (c0 l) = CL nil E l.
Proof. destruct l; reflexivity. Qed.
Definition phase n := exists k, 2*n+2=3*k.
Lemma zero_v z : runs t 8 (X 0 0 (V z)) (X 0 2 z).
Proof. destruct h,z; reflexivity. Qed.
Lemma gate_v n z : phase n ->
   runs t (4*n+8) (X 0 n (V z)) (X (S (2*n)) 0 (R z)).
Proof.
  intros [k eq]. via (after_v h _ _ _). rewrite <- zero_enter.
  replace (2*n+2) with (S (2*n+1)) in eq by lia.
  change (c0 (zeros (2*n+1) (c1 (c1 z)))) with (zeros (S (2*n+1)) (c1 (c1 z))).
  rewrite eq. via (three k nil (c1 (c1 z))).
  rewrite <-eq. replace (S (2*n+1)) with (S (S (2*n))) by lia.
  assert (end0:runs t 2 (CR (ones (S (S (2*n))) nil) E (c1 (c1 z)))
      (X (S (2*n)) 0 (R z))).
  { destruct h;reflexivity. }
  last end0. all:lia.
Qed.
Lemma gate_r n : phase n ->
   runs t (4*n+8) (X 0 n (R nil)) (final n).
Proof.
  intros [k eq]. via (after_r h _ _ _). rewrite <-zero_enter,<-c0_comm.
  rewrite eq. via (three k nil (c0 (c1 nil))).
  unfold final. replace (2*n+4) with (S (S (3*k))) by lia.
  assert (end0:runs t 2 (CR (ones (3*k) nil) E (c0 (c1 nil)))
                  (CR (ones (S (S (3*k))) nil) Z nil)).
  { destruct h;reflexivity. }
  last end0. all:lia.
Qed.
End Motion.
Print Assumptions one_v.
Print Assumptions gate_r.
