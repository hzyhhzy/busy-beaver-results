From Higher Require Import Core.
From Thread Require Export Bits.

Section Motion.
Local Notation t := body.

Lemma pass_down l r : runs t 2 (CL (c1 (c1 l)) I r) (CR (c0 l) A (c0 r)).
Proof. destruct l,r;reflexivity. Qed.
Lemma more_v p n z : even n -> runs t (2*n+6) (X (S (S p)) n (V z))
                 (X p 0 (vs (S n) (U (U z)))).
Proof.
  intro h. via (after_v _ _ _ h). unfold vs,X,U.
  replace (2*S n) with (S (2*n+1)) by lia. last (pass_down (ones p nil) _). all:lia.
Qed.
Lemma more_r p n z : even n -> runs t (2*n+6) (X (S (S p)) n (R z))
                 (X p 0 (vs (S n) (R z))).
Proof.
  intro h. via (after_r _ _ _ h). unfold vs,X,R.
  replace (2*S n) with (2*n+2) by lia. rewrite c0_comm. last (pass_down (ones p nil) _). all:lia.
Qed.

Lemma singleton r : runs t 2 (CL (c1 nil) I r) (CR nil H (c0 r)).
Proof. destruct r; reflexivity. Qed.
Lemma one_r n z : even n -> runs t (4*n+10) (X 1 n (R z)) (X 0 (add2 n) z).
Proof.
  intro h. via (after_r _ _ _ h). via (singleton _).
  unfold X,add2. replace (2*(n+2)) with (S (S (2*n+2))) by lia.
  last (gscan (S (2*n+2)) nil z). all:lia.
Qed.
Lemma spill n z : even n ->
 runs t (4*n+11) (CR (ones (S(S(2*n+1))) nil) A (c1 z)) (X 1 (add2 n) z).
Proof.
  intro h. via (au _ _). replace (S(S(2*n+1))) with (2*n+3) by lia.
  rewrite <-ones_cat. via (dscan n C (or_introl eq_refl) _ _ h).
  assert (run:runs t 4 (CL (ones 3 nil) C (zeros (2*n) (c1 z)))
                       (CL nil C (zeros (S(S(S(S(2*n))))) (c1 z)))).
  { cbn [zeros]. reflexivity. }
  via run. unfold X,add2. replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia.
  last (dturn _ nil z). all:lia.
Qed.
Lemma one_v n z : even n -> runs t (8*n+20) (X 1 n (V z)) (X 1 (add2 n) z).
Proof.
  intro h. via (after_v _ _ _ h). via (singleton _).
  via (gscan (S (2*n+1)) nil (c1 z)).
  last (spill n z h). all:lia.
Qed.

End Motion.
Print Assumptions one_v.
