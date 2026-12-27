From Higher Require Import Core.

(* A binary 12-state machine using an unbounded stack of 01 tokens.
   This is a finite checkpoint construction, with no halt edge. *)
Definition firm (q:State) (b:bool) :=
  match q,b with
  | A,false => right true B | A,true => right true H
  | B,false => right true A | B,true => left true C
  | C,false => right true C | C,true => left false G
  | D,false => left true K | D,true => left false D
  | E,false => right true J | E,true => left false E
  | F,false => left false K | F,true => left false F
  | G,false => right false J | G,true => left true G
  | H,false => right true I | H,true => left true E
  | I,false => left true D | I,true => left true F
  | J,false => right false A | J,true => left false J
  | K,false => right false L | K,true => left true G
  | L,false => right true G | L,true => left true E
  | Mm,_ | Nn,_ => right false A
  | Z,_ => right false Z
  end.
Local Notation t := firm.
Lemma never_Z n c d : state c <> Z -> runs t n c d -> state d <> Z.
Proof.
  revert c. induction n; intros c Hc Hr.
  - unfold runs in Hr. cbn in Hr. injection Hr as <-. exact Hc.
  - apply (IHn (step t c)).
    + destruct c as [l [] [] r]; cbn in Hc; try contradiction; discriminate.
    + unfold runs in *. cbn [exec] in Hr. destruct (state c); assumption || contradiction.
Qed.

(* All of the following windows are proved with arbitrary exterior tape. *)
Lemma a00 l r : runs t 2 (CR l A (V r)) (CR (c1 (c1 l)) A r).
Proof. destruct r; reflexivity. Qed.
Lemma a0 l r : runs t 1 (CR l A (c0 r)) (CR (c1 l) B r).
Proof. destruct r; reflexivity. Qed.
Lemma a11 l r : runs t 3 (CR l A (c1 (U r))) (CL l E (R r)).
Proof. reflexivity. Qed.
Lemma a100 l r : runs t 5 (CR l A (c1 (V r))) (CL l D (V (c1 r))).
Proof. destruct r; reflexivity. Qed.
Lemma a101 l r : runs t 5 (CR l A (c1 (R r))) (CL l F (V (c1 r))).
Proof. reflexivity. Qed.
Lemma e00 l r : runs t 2 (CR l E (V r)) (CR (c0 (c1 l)) A r).
Proof. destruct r; reflexivity. Qed.
Lemma eL l r : runs t 2 (CL (c0 l) E (c0 r)) (CR (c0 (c1 l)) A r).
Proof. destruct l,r; reflexivity. Qed.
Lemma g011 l r : runs t 8 (CL (c0 l) G (c1 (c1 r))) (CR (V l) A (c1 r)).
Proof. destruct l; reflexivity. Qed.
Lemma g1 l r : runs t 1 (CL (c1 l) G r) (CL l G (c1 r)).
Proof. reflexivity. Qed.
Lemma d10 l r : runs t 2 (CL (c0 (c1 l)) D r) (CL l G (c1 (c1 r))).
Proof. reflexivity. Qed.
Lemma f10 l r : runs t 2 (CL (c0 (c1 l)) F r) (CL l G (c1 (c0 r))).
Proof. reflexivity. Qed.
Lemma d000 l r : runs t 7 (CL (c0 (V l)) D r) (CR (c0 l) A (V r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma d0100 l r : runs t 8 (CL (V (c1 (c0 l))) D r) (CR (c0 l) A (c0 (V r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma f0000 l r : runs t 5 (CL (V l) F (V r)) (CR (V (c1 (c0 l))) A r).
Proof. destruct l,r; reflexivity. Qed.
Lemma b11 l r : runs t 2 (CR (c1 l) B (c1 r)) (CL l G (R r)).
Proof. reflexivity. Qed.

Lemma scanA n l r : runs t (2*n) (CR l A (zeros (2*n) r)) (CR (ones (2*n) l) A r).
Proof.
  revert l. induction n; intros l; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  via (a00 l (zeros (2*n) r)).
  cbn [ones]. rewrite <- !c1_comm. last (IHn _). all:lia.
Qed.
Lemma scanG n l r : runs t n (CL (ones n l) G r) (CL l G (ones n r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  via (g1 (ones n l) r). cbn [ones]. rewrite <- c1_comm. last (IHn _). all:lia.
Qed.
Lemma erase q n l r : q=D \/ q=E \/ q=F ->
  runs t n (CL (ones n l) q r) (CL l q (zeros n r)).
Proof.
  intros Hq. revert r. induction n; intros r; [reflexivity|].
  assert (a:runs t 1 (CL (c1 (ones n l)) q r) (CL (ones n l) q (c0 r)))
    by (destruct Hq as [-> | [-> | ->]]; reflexivity).
  via a. cbn [zeros]. rewrite <- c0_comm. last (IHn _). all:lia.
Qed.

Fixpoint stk p := match p with 0 => nil | S k => c1 (c0 (stk k)) end.
Definition X p j n z :=
  CR (ones (2*n) (c0 (ones j (c0 (stk p))))) A (c1 z).
Definition ut n := 4*n+5.
Lemma inc p j n z : runs t (ut n) (X p j n (U z)) (X p (S j) n z).
Proof.
  unfold X. via (a11 _ _). via (erase E (2*n) _ _ (or_intror (or_introl eq_refl))).
  unfold R. rewrite c0_comm. via (eL _ _). last (scanA _ _ _). all:unfold ut;lia.
Qed.
Lemma incs p k j n z : runs t (k*ut n) (X p j n (ones k z)) (X p (k+j) n z).
Proof.
  revert j. induction k; intros j; [reflexivity|].
  via (inc _ _ _ (ones k z)). replace (S k+j) with (k+S j) by lia.
  last (IHk _). all:lia.
Qed.
Lemma inc0 p k z : runs t (5*k) (X p 0 0 (ones k z)) (X p k 0 z).
Proof. pose proof (incs p k 0 0 z) as h. rewrite Nat.add_0_r in h. last h. unfold ut;lia. Qed.

Lemma preV p j n z : runs t (2*n+5) (X p j n (V z))
  (CL (c0 (ones j (c0 (stk p)))) D (V (zeros (2*n) (c1 z)))).
Proof.
  unfold X. via (a100 _ _). unfold V. rewrite <- !c0_comm.
  last (erase D _ _ _ (or_introl eq_refl)). all:lia.
Qed.
Lemma preR p j n z : runs t (2*n+5) (X p j n (R z))
  (CL (c0 (ones j (c0 (stk p)))) F (V (zeros (2*n) (c1 z)))).
Proof.
  unfold X. via (a101 _ _). unfold V. rewrite <- !c0_comm.
  last (erase F _ _ _ (or_intror (or_intror eq_refl))). all:lia.
Qed.
Lemma preG p j z : runs t (j+8)
    (CL (ones j (c0 (stk p))) G (c1 (c1 z))) (X p 0 0 (ones j z)).
Proof.
  via (scanG j _ _). rewrite !c1_comm. last (g011 _ _).
Qed.
Lemma posV p j n z : runs t (2*n+j+15)
  (X p (S j) n (V z)) (X p 0 0 (ones j (vs (S n) (U z)))).
Proof.
  via (preV _ _ _ _). via (d10 _ _).
  unfold vs. replace (2*S n) with (S (S (2*n))) by lia. last (preG _ _ _). all:lia.
Qed.
Lemma posR p j n z : runs t (2*n+j+16)
  (X p (S (S j)) n (R z)) (X p 0 0 (ones j (vs (S n) (R z)))).
Proof.
  via (preR _ _ _ _). via (f10 _ _). via (g1 _ _).
  unfold vs,R,V. rewrite c0_comm. replace (2*S n) with (S (S (2*n))) by lia.
  last (preG _ _ _). all:lia.
Qed.

Lemma ground n z : runs t (4*n+16)
  (X 0 0 n (V z)) (X 0 0 (n+2) z).
Proof.
  via (preV _ _ _ _). via (d000 nil _).
  unfold X. replace (2*(n+2)) with (S (S (S (S (2*n))))) by lia.
  pose proof (scanA (n+2) nil (c1 z)) as h.
  replace (2*(n+2)) with (S (S (S (S (2*n))))) in h by lia.
  last h. all:lia.
Qed.
Lemma pushR p n z : runs t (4*n+10)
  (X p 0 n (R z)) (X (S p) 0 n z).
Proof. via (preR _ _ _ _). via (f0000 _ _). last (scanA _ _ _). all:lia. Qed.
Lemma reachB n l r : runs t (2*n+1)
    (CR l A (c0 (zeros (2*n) r))) (CR (c1 (ones (2*n) l)) B r).
Proof.
  rewrite <- c0_comm. via (scanA n _ _). last (a0 _ _).
Qed.
Lemma popV p n z : runs t (6*n+32)
  (X (S p) 0 n (V z)) (X p 0 0 (ones (2*n+2) (R z))).
Proof.
  via (preV _ _ _ _). via (d0100 _ _).
  assert (h:2*(n+2)=S (S (S (S (2*n))))) by lia.
  pose proof (reachB (n+2) (c0 (stk p)) (c1 z)) as a.
  rewrite h in a. via a. via (b11 _ _).
  replace (2*n+2) with (S (S (2*n))) by lia.
  via (g1 _ _). via (g1 _ _).
  last (preG p (S (S (2*n))) _). all:lia.
Qed.

(* Exact recurrence. f is the basic numerical function at a fixed
   stack height. R runs at even raw rank 2k and restores one stack token. *)
Fixpoint ladder (f:nat->nat) j n :=
  match j with 0 => f n | S i => Nat.iter (S n) (ladder f i) 0 end.
Fixpoint descend (f:nat->nat) k n :=
  match k with
  | 0 => n
  | S i => descend f i (ladder f (S (2*i)) n)
  end.
Fixpoint base p n :=
  match p with 0 => n+2 | S a => descend (base a) (S n) 0 end.
Definition W p := ladder (base p).
Definition T p := descend (base p).

Fixpoint costs (f c:nat->nat) j n :=
  match j with
  | 0 => c n
  | S i => 2*n+6*i+20+spent (ladder f i) (costs f c i) (S n) 0
                       +4*ladder f (S i) n
  end.
Fixpoint fees (f c:nat->nat) k n :=
  match k with
  | 0 => 4*n+10
  | S i => 2*n+6*(2*i)+16+spent (ladder f (2*i)) (costs f c (2*i)) (S n) 0
                           +fees f c i (ladder f (S (2*i)) n)
  end.
Fixpoint initial p n :=
  match p with 0 => 4*n+16 | S a => 16*n+42+fees (base a) (initial a) (S n) 0 end.
Definition Wtime p := costs (base p) (initial p).
Definition Ttime p := fees (base p) (initial p).

Definition validV p j f c := forall n z,
  runs t (c n) (X p j n (V z)) (X p j (f n) z).
Definition validR p k f c := forall n z,
  runs t (c n) (X p (2*k) n (R z)) (X (S p) 0 (f n) z).
Lemma vseq p j f c : validV p j f c -> forall k n z,
  runs t (spent f c k n) (X p j n (vs k z)) (X p j (Nat.iter k f n) z).
Proof.
  intros Hc k n z. revert z. induction k; intros z; [reflexivity|].
  rewrite vs_more. via (IHk (V z)). last (Hc _ _).
Qed.
Lemma chainV p f c : validV p 0 f c -> forall j,
  validV p j (ladder f j) (costs f c j).
Proof.
  intros Hc j. induction j; [exact Hc|]. intros n z.
  via (posV p j n z). via (inc0 p j _).
  via (vseq p j _ _ IHj (S n) 0 (U z)).
  last (inc p j (ladder f (S j) n) z).
  all:change (ut (ladder f (S j) n)) with (4*ladder f (S j) n+5);
    cbn [costs];lia.
Qed.
Lemma chainR p f c : validV p 0 f c -> forall k,
  validR p k (descend f k) (fees f c k).
Proof.
  intros Hc k. induction k; [exact (pushR p)|]. intros n z.
  replace (2*S k) with (S (S (2*k))) by lia.
  via (posR p (2*k) n z). via (inc0 p (2*k) _).
  via (vseq p (2*k) _ _ (chainV p f c Hc (2*k)) (S n) 0 (R z)).
  last (IHk (ladder f (S (2*k)) n) z).
  all:cbn [fees];lia.
Qed.
Lemma at_zero p : validV p 0 (base p) (initial p).
Proof.
  induction p; [exact ground|]. intros n z.
  via (popV p n z). via (inc0 p (2*n+2) (R z)).
  replace (2*n+2) with (2*S n) by lia.
  last (chainR p _ _ IHp (S n) 0 z).
  all:cbn [initial];lia.
Qed.
Theorem execute_V p j : validV p j (W p j) (Wtime p j).
Proof. apply chainV. apply at_zero. Qed.
Theorem execute_R p k : validR p k (T p k) (Ttime p k).
Proof. apply chainR. apply at_zero. Qed.

(* Fast-growing functions at all ordinals below omega^2 and at its limit. *)
Fixpoint Fbase p x :=
  match p with 0 => S x | S i => rise (Fbase i) x x end.
Definition Fomega2 x := Fbase x x.
Lemma Ffast p : fast 1 (Fbase p).
Proof. induction p; [exact succ_fast|]. intros x. apply rise_fast. assumption. Qed.
Lemma lfast f : fast 2 f -> forall k, fast 2 (ladder f k).
Proof.
  intros Hf k. induction k; [exact Hf|].
  intros n. cbn [ladder]. pose proof (iter_fast _ _ (S n) 0 IHk). lia.
Qed.
Lemma dfloor f : fast 2 f -> forall k n, n+2*k<=descend f k n.
Proof.
  intros Hf k. induction k; intros n; [cbn;lia|].
  cbn [descend]. specialize (IHk (ladder f (S (2*k)) n)).
  pose proof (lfast _ Hf (S (2*k)) n). lia.
Qed.
Lemma bfast p : fast 2 (base p).
Proof.
  induction p.
  - intros n;cbn;lia.
  - intros n. change (n+2<=descend (base p) (S n) 0).
    pose proof (dfloor _ IHp (S n) 0). lia.
Qed.
Lemma ldom f g : fast 2 f -> dominates 2 f g -> forall k,
  dominates 2 (ladder f k) (rise g k).
Proof.
  intros Hf Hd k. induction k; [exact Hd|].
  intros x v Hv. change (2*Nat.iter (x+1) (rise g k) x+2 <=
    Nat.iter (S v) (ladder f k) 0).
  replace (S v) with ((x+1)+(v-x)) by lia.
  rewrite (iter_cat _ (x+1) (v-x)). apply (iter_dom 2 _ _ IHk).
  pose proof (iter_fast _ _ (v-x) 0 (lfast _ Hf k)). lia.
Qed.
Lemma seed f : fast 2 f -> forall k y, 2<=y -> 2*k+4<=ladder f k y.
Proof.
  intros Hf k. induction k; intros y Hy.
  - cbn [ladder]. pose proof (Hf y);lia.
  - change (2*S k+4 <= Nat.iter (S y) (ladder f k) 0).
    specialize (IHk (ladder f k 0)).
    pose proof (lfast _ Hf k 0) as a. specialize (IHk ltac:(lia)).
    pose proof (lfast _ Hf k (ladder f k (ladder f k 0))) as b.
    eapply Nat.le_trans with (m:=Nat.iter 3 (ladder f k) 0).
    + change (2*S k+4 <= ladder f k (ladder f k (ladder f k 0))). lia.
    + apply (iter_rank _ 2);[apply lfast;assumption|lia].
Qed.
Lemma diagonal f g : fast 2 f -> fast 1 g -> dominates 2 f g ->
  forall k y x, x<=k -> 2<=y -> 2*rise g x x+2<=ladder f (S k) y.
Proof.
  intros Hf Hg Hd k y x Hx Hy.
  change (2*rise g x x+2 <= Nat.iter (S y) (ladder f k) 0).
  eapply Nat.le_trans with (m:=Nat.iter 3 (ladder f k) 0).
  - change (2*rise g x x+2 <= ladder f k (ladder f k (ladder f k 0))).
    eapply Nat.le_trans with (m:=2*rise g k x+2).
    + pose proof (rise_rank g x k x Hg Hx). lia.
    + apply (ldom f g Hf Hd k).
      pose proof (lfast f Hf k 0). pose proof (seed f Hf k (ladder f k 0) ltac:(lia)). lia.
  - apply (iter_rank _ 2);[apply lfast;assumption|lia].
Qed.
Theorem all_limits p : dominates 2 (base p) (Fbase p).
Proof.
  induction p.
  - intros x n Hn. cbn [base Fbase]. lia.
  - intros x [|n] Hn; [lia|].
    change (2*rise (Fbase p) x x+2<=descend (base p) (S (S n)) 0).
    set (y:=ladder (base p) (S (2*S n)) 0).
    change (2*rise (Fbase p) x x+2<=descend (base p) n
              (ladder (base p) (S (2*n)) y)).
    eapply Nat.le_trans with (m:=ladder (base p) (S (2*n)) y).
    + apply (diagonal _ _ (bfast p) (Ffast p) IHp); [lia|].
      apply (lfast _ (bfast p) (S (2*S n)) 0).
    + pose proof (dfloor _ (bfast p) n (ladder (base p) (S (2*n)) y));lia.
Qed.
Theorem all_ranks p j : dominates 2 (W p j) (rise (Fbase p) j).
Proof. apply ldom; [apply bfast|apply all_limits]. Qed.

Lemma value_floor x : 2*x+1<=Fomega2 x.
Proof.
  destruct x as [|x]; [reflexivity|].
  change (2*S x+1<=Nat.iter (S x+1) (rise (Fbase x) x) (S x)).
  pose proof (iter_fast _ _ (S x+1) (S x) (rise_fast _ x (Ffast x))). lia.
Qed.
Lemma stk_count p : count (stk p)=p.
Proof. induction p; [reflexivity|]. cbn [stk count]. now rewrite count0,IHp. Qed.
Lemma mass p j n z : score (X p j n z) = p+j+2*n+1+count z.
Proof.
  unfold X. rewrite scoreR, count_ones, count0, count_ones, count0, stk_count.
  cbn [count]. lia.
Qed.
Definition start x := X x 0 (2*x+2) (V nil).
Definition value x := W x 0 (2*x+2).
Definition target x := X x 0 (value x) nil.
Definition duration x := Wtime x 0 (2*x+2).

Theorem checkpoint x :
  runs t (duration x) (start x) (target x) /\
  2*Fomega2 x+2<=value x /\
  x+4*Fomega2 x+5<=score (target x) /\
  forall m, runs t m (start x) (target x) -> 2*Fomega2 x+2<=m.
Proof.
  assert (Hv:2*Fomega2 x+2<=value x) by
    (exact (all_limits x x (2*x+2) (Nat.le_refl _))).
  split; [exact (execute_V x 0 (2*x+2) nil)|].
  split; [exact Hv|].
  assert (Ha:score (target x)=x+2*value x+1) by
    (unfold target;rewrite mass;cbn [count];lia).
  split; [lia|].
  intros m Hm. pose proof (time_score Hm) as Htime.
  assert (Hi:score (start x)=5*x+5) by
    (unfold start;rewrite mass;change (count (V nil)) with 0;lia).
  pose proof (value_floor x). lia.
Qed.

(* Two blank entrances. The tail of zeros supplies arbitrary numbers
   of successive v commands. The H entry first executes r to push. *)
Lemma first_H : runs t 25 (blank H) (X 0 0 0 (R nil)).
Proof. reflexivity. Qed.
Lemma blank_H : runs t 35 (blank H) (X 1 0 0 nil).
Proof. via first_H. last (pushR 0 0 nil). Qed.
Lemma blank_I : runs t 10 (blank I) (X 0 0 1 nil).
Proof. reflexivity. Qed.
Lemma again p k n :
  runs t (spent (W p 0) (Wtime p 0) k n)
    (X p 0 n nil) (X p 0 (Nat.iter k (W p 0) n) nil).
Proof.
  pose proof (vseq _ _ _ _ (execute_V p 0) k n nil) as a.
  unfold vs in a. rewrite zeros_nil in a. exact a.
Qed.
Theorem H_iterations k :
  runs t (35+spent (W 1 0) (Wtime 1 0) k 0) (blank H)
    (X 1 0 (Nat.iter k (W 1 0) 0) nil).
Proof. via blank_H. last (again 1 k 0). Qed.
Theorem I_iterations k :
  runs t (10+spent (W 0 0) (Wtime 0 0) k 1) (blank I)
    (X 0 0 (Nat.iter k (W 0 0) 1) nil).
Proof. via blank_I. last (again 0 k 1). Qed.

Print Assumptions H_iterations.
Print Assumptions I_iterations.
Print Assumptions never_Z.
Print Assumptions execute_V.
Print Assumptions execute_R.
Print Assumptions all_ranks.
Print Assumptions checkpoint.
