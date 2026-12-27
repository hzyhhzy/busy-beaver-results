From Higher Require Export Levels.
From Higher Require Core.
From Higher Require Export Tape.

(* Import the arithmetic only. These statements use the wider tape. *)
Definition U := c1.
Definition V r := c0 (c0 r).
Definition R r := c0 (c1 r).
Definition vs m r := zeros (2*m) r.
Lemma vs_more n r : vs (S n) r = vs n (V r).
Proof. unfold vs. replace (2*S n) with (2*n+2) by lia. rewrite <- zeros_cat. reflexivity. Qed.
Definition spent := Higher.Core.spent.
Definition achieves (t:TM) k s :=
  exists y, runs t k (blank A) y /\ state y=Z /\ score y=s.
