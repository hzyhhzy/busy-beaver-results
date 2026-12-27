From Cascade Require Export Tables.
From Higher Require Export Core.

Lemma rightward k l r : runs body k (CR l A (zeros k r))
                                  (CR (ones k l) A r).
Proof.
  revert l. induction k; intros l; [reflexivity|].
  assert (p:runs body 1 (CR l A (c0 (zeros k r))) (CR (c1 l) A (zeros k r))).
  { destruct (zeros k r); reflexivity. }
  via p. cbn [ones]. rewrite <-c1_comm. last (IHk _).
Qed.
Lemma pairs n l r : runs body (2*n) (CL (ones (2*n) l) C r)
                                   (CL l C (zeros (2*n) r)).
Proof.
  revert r. induction n as [|n IH]; intro r; [reflexivity|].
  replace (2*S n) with (S(S(2*n))) by lia.
  assert (p:runs body 2 (CL (c1(c1(ones (2*n) l))) C r)
                        (CL (ones (2*n) l) C (c0(c0 r)))) by reflexivity.
  via p. cbn [zeros]. rewrite <- !c0_comm. last (IH _). all:lia.
Qed.
Lemma au l z : runs body 2 (CR l A (c1 (c1 z))) (CL (c1 l) C (c1 z)).
Proof. reflexivity. Qed.
Lemma cend l r : runs body 2 (CL (c0 l) C (c0 r)) (CR (c0(c1 l)) A r).
Proof. destruct l,r;reflexivity. Qed.
Lemma inc j n z : runs body (ut n) (X j n (U z)) (X (S j) n z).
Proof.
  unfold X. rewrite !seg_ones.
  via (au _ _).
  replace (2*n+1) with (S(2*n)) by lia.
  pose proof (pairs (S n) (c0 (ones j nil)) (c1 z)) as h.
  replace (2*S n) with (S(S(2*n))) in h by lia. via h.
  via (cend _ _). last (rightward (S(2*n)) _ _).
  all:unfold ut;lia.
Qed.
Definition incs := any_incs _ inc.
Definition incs0 := any_incs0 _ inc.
Lemma spill k z : runs body (4*k+5)
         (CR (ones (2*k) nil) A (c1(c1 z))) (X 0 k z).
Proof.
  via (au _ _).
  rewrite <-c1_comm.
  via (pairs k (c1 nil) _).
  assert (d:forall r,runs body 2 (CL (c1 nil) C r) (CR nil A (c0 r)))
       by (intro;destruct r;reflexivity).
  via (d _).
  unfold X. rewrite seg_ones.
  replace (2*k+1) with (S(2*k)) by lia.
  last (rightward (S(2*k)) _ _). all:lia.
Qed.
Lemma fscan k l r : runs body k (CL (ones k l) F r) (CL l F (zeros k r)).
Proof.
  revert r. induction k; intro r; [reflexivity|].
  assert (p:runs body 1 (CL (c1 (ones k l)) F r) (CL (ones k l) F (c0 r)))
    by reflexivity.
  via p. cbn [zeros]. rewrite <- c0_comm. last (IHk _).
Qed.
Lemma fstop l r : runs body 1 (CL (c0 l) F r) (CL l G (c0 r)).
Proof. destruct l;reflexivity. Qed.
Definition command (b:bool) := if b then R else V.
Definition trailer (b:bool) z := if b then R z else U (U z).
Lemma begin_left b l z :
    runs body 5 (CR l A (c1 (command b z))) (CL l F (c0 (trailer b z))).
Proof. destruct b,l,z; reflexivity. Qed.
Lemma reach_g b p n z : runs body (2*n+7) (X p n (command b z))
                        (CL (ones p nil) G (zeros (2*n+3) (trailer b z))).
Proof.
  unfold X. rewrite seg_ones.
  via (begin_left _ _ _). via (fscan (2*n+1) _ _).
  rewrite c0_comm.
  replace (2*n+3) with (S (S (2*n+1))) by lia.
  last (fstop _ _). all:lia.
Qed.

Lemma preserve k r : runs body (k+1) (CL (ones k nil) H r)
                                      (CR (c1 nil) A (ones k r)).
Proof.
  revert r. induction k;intros r; [reflexivity|].
  assert (h:runs body 1 (CL (c1(ones k nil)) H r) (CL (ones k nil) H (c1 r)))
   by reflexivity.
  via h. cbn [ones]. rewrite <-c1_comm. last (IHk _). all:lia.
Qed.
Lemma go_back j r : runs body (j+3) (CL (ones (S (S j)) nil) G r)
                            (CR (c1 nil) A (ones (S j) (c0 r))).
Proof.
  assert (h:runs body 2 (CL (ones (S(S j)) nil) G r)
                             (CL (ones j nil) H (c1(c0 r)))) by reflexivity.
  via h. cbn [ones]. rewrite <-c1_comm. last (preserve j _). all:lia.
Qed.
Lemma more b j n z : runs body (2*n+j+10) (X (S(S j)) n (command b z))
      (X 0 0 (ones j (vs (n+2) (trailer b z)))).
Proof.
  via (reach_g b _ _ z).
  unfold X,vs. replace (2*(n+2)) with (S (2*n+3)) by lia.
  last (go_back j _). all:lia.
Qed.
Lemma bottom b n z : runs body (2*n+7) (X 0 n (command b z))
                        (CR nil G (vs (n+2) (trailer b z))).
Proof.
  unfold vs. replace (2*(n+2)) with (S (2*n+3)) by lia.
  pose proof (reach_g b 0 n z) as h.
  cbn [ones zeros] in *. destruct (zeros (2*n+3) (trailer b z)); exact h.
Qed.
Lemma single b n z : runs body (4*n+13) (X 1 n (command b z))
                        (CR (ones (2*n+5) nil) A (trailer b z)).
Proof.
  via (reach_g b 1 n z).
  assert (h:forall r,runs body 2 (CL (c1 nil) G r) (CR (c1 nil) A (c0 r)))
    by (intro;reflexivity).
  via (h _). replace (2*n+4) with (S (2*n+3)) by lia.
  replace (2*n+5) with (S(S(2*n+3))) by lia.
  pose proof (rightward (S (2*n+3)) (c1 nil) (trailer b z)) as H.
  rewrite c1_comm in H. last H. all:lia.
Qed.
Lemma one_v : call body 1 add2 ot.
Proof.
  intros n z. via (single false n z).
  assert (h:runs body (ut (n+2)) (CR (ones (2*n+5) nil) A (trailer false z))
                         (X 1 (add2 n) z)).
  { pose proof (inc 0 (n+2) z) as h.
    unfold X in h |- *. unfold add2. replace (2*n+5) with (2*(n+2)+1) by lia.
    rewrite seg_ones in h. exact h. }
  last h. all:unfold ot,ut;lia.
Qed.
Lemma one_r n z : runs body (one_fee n) (X 1 n (R (U z))) (X 0 (add3 n) z).
Proof.
  via (single true n (U z)).
  assert (h:runs body 1 (CR (ones (2*n+5) nil) A (trailer true (U z)))
                      (CR (ones (S (2*n+5)) nil) A (c1(c1 z)))) by reflexivity.
  via h. replace (S(2*n+5)) with (2*(n+3)) by lia.
  last (spill (n+3) z). all:unfold one_fee;lia.
Qed.
Print Assumptions more.
Print Assumptions one_v.
Print Assumptions one_r.
