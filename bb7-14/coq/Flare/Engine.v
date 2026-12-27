From Higher Require Import Core.
From Flare Require Export Bits.

Section Motion.
Local Notation t := body.

Lemma pass_down l r : runs t 2 (CL (c1 (c1 l)) E r) (CR (c0 l) A (c0 r)).
Proof. destruct l,r;reflexivity. Qed.
Lemma more_v p n z : runs t (2*n+6) (X (S (S p)) n (V z))
                 (X p 0 (vs (S n) (U (U z)))).
Proof.
  via (after_v _ _ _). unfold vs,X,U.
  replace (2*S n) with (S (2*n+1)) by lia. last (pass_down (ones p nil) _). all:lia.
Qed.
Lemma more_r p n z : runs t (2*n+6) (X (S (S p)) n (R z))
                 (X p 0 (vs (S n) (R z))).
Proof.
  via (after_r _ _ _). unfold vs,X,R.
  replace (2*S n) with (2*n+2) by lia. rewrite c0_comm. last (pass_down (ones p nil) _). all:lia.
Qed.

Lemma singleton r : runs t 2 (CL (c1 nil) E r) (CR nil G (c0 r)).
Proof. destruct r; reflexivity. Qed.
Lemma one_r n z : runs t (4*n+10) (X 1 n (R z)) (X 0 (add2 n) z).
Proof.
  via (after_r _ _ _). via (singleton _).
  unfold X,add2. replace (2*(n+2)) with (S (S (2*n+2))) by lia.
  last (gscan (S (2*n+2)) nil z). all:lia.
Qed.
Lemma spill k z : runs t (2*(2*k)+7) (CR (ones (S (2*k)) nil) A (c1 z))
                         (X 1 (S k) z).
Proof.
  via (au _ _). replace (S (2*k)) with (2*k+1) by lia.
  rewrite <- ones_cat. via (dscan k _ _).
  assert (run:runs t 2 (CL (ones 1 nil) D (zeros (2*k) (c1 z)))
                       (CL nil D (zeros (S (S (2*k))) (c1 z)))).
  { cbn [zeros].  reflexivity. }
  via run. unfold X. replace (2*S k) with (S (S (2*k))) by lia.
  last (dturn (S (S (2*k))) nil z). all:lia.
Qed.
Lemma one_v n z : runs t (8*n+20) (X 1 n (V z)) (X 1 (add2 n) z).
Proof.
  via (after_v _ _ _). via (singleton _).
  via (gscan (S (2*n+1)) nil (c1 z)).
  replace (S (S (2*n+1))) with (S (2*(S n))) by lia.
  unfold add2. replace (n+2) with (S (S n)) by lia.
  last (spill (S n) z). all:lia.
Qed.

End Motion.
Print Assumptions one_v.
