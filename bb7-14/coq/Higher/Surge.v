From Higher Require Import Core Upper.

Definition surge (q:State) (b:bool) :=
  match q,b with
  | A,false => right true D | A,true => right true G
  | B,false => right true H | B,true => left false C
  | C,false => right true J | C,true => left false B
  | D,false => right true A | D,true => left true D
  | E,false => right true E | E,true => right false L
  | F,false => right true D | F,true => left false F
  | G,false => right true I | G,true => left true B
  | H,false => right false D | H,true => left true C
  | I,false => left true H | I,true => left true F
  | J,false => left false K | J,true => left false D
  | K,false => left false E | K,true => left false J
  | L,false => right true Z | L,true => left true J
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.
Definition surgeN (q:State) (b:bool) :=
  match q,b with
  | A,false => right true B | A,true => left true I
  | B,false => left true C | B,true => left true H
  | C,false => right false F | C,true => left true D
  | D,false => right true E | D,true => left false I
  | E,false => left false J | E,true => left false F
  | F,false => right true G | F,true => left true F
  | G,false => right true F | G,true => right true A
  | H,false => right true F | H,true => left false H
  | I,false => right true C | I,true => left false D
  | J,false => left false K | J,true => left false E
  | K,false => right true K | K,true => right false L
  | L,false => right true Z | L,true => left true E
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.
Definition surgeID q :=
  match q with
  | A => G | B => I | C => D | D => F | E => K | F => H | G => A | H => C | I => B | J => E | K => J | L => L
  | Mm => Mm | Nn => Nn | Z => Z end.
Lemma code : isocode surge surgeN surgeID false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Definition surgeR (q:State) (b:bool) :=
  match q,b with | K,false => right false E | _,_ => surge q b end.
Definition surgeRN (q:State) (b:bool) :=
  match q,b with | J,false => right false K | _,_ => surgeN q b end.
Lemma codeR : isocode surgeR surgeRN surgeID false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

(* Both tables cost two steps more on every positive expansion than Dune.
   The common result functions for odd levels stay unchanged. *)
Definition pt1 n := 8*n+30.
Definition up j (f p:nat->nat) n :=
  2*n+8*j+26+8*Nat.iter (n+2) f 0 + spent f p (n+2) 0.
Fixpoint costs (f p:nat->nat) b i :=
  match i with
  | 0 => p
  | S k => up (2*k+b) (tower f k) (costs f p b k)
  end.
Definition oddt := costs add2 pt1 1.
Definition rt n := 4*n+10.
Definition baseD d n := Odd (n+d) 0+n+d+2.
Definition baseT d n := 20*n+30+18*d+oddt (n+d) 0+rt (Odd (n+d) 0).
Definition evenD d := tower (baseD d).
Definition evenT d := costs (baseD d) (baseT d) 0.
Definition jump d s := evenD d (s+d) 0+s+d+2.
Definition time d s := 20*s+18+18*d+evenT d (s+d) 0+rt (evenD d (s+d) 0).
Definition first d := jump d 1.
Definition final d := jump d (first d).
Definition total d := 38+time d 1+time d (first d)+(4*final d+13+2*d).
Definition result d := 2*final d+4+2*d.
Definition work (wide:bool) := if wide then surge else surgeR.
Definition normal (wide:bool) := if wide then surgeN else surgeRN.

Section Run.
Variable wide : bool.
Let t := work wide.
Let d := digit wide.
Lemma ident : isocode t (normal wide) surgeID false.
Proof. destruct wide; [apply code|apply codeR]. Qed.

(* 11 and 100 enter opposite phases of the B/C erasing sweep.
   On an encountered separator C sees a zero on its right before J
   crosses to the rank on the left. *)
Lemma a00 l r : runs t 2 (CR l A (V r)) (CR (c1 (c1 l)) A r).
Proof. destruct wide,r; reflexivity. Qed.
Lemma a11 l r : runs t 3 (CR l A (c1 (c1 r))) (CL l C (c0 (c1 r))).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma a100 l r : runs t 5 (CR l A (c1 (V r))) (CL l B (c0 (c1 (c1 r)))).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma a101 l r : runs t 5 (CR l A (c1 (R r))) (CL l F (V (c1 r))).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma b11 l r : runs t 2 (CL (c1 (c1 l)) B r) (CL l B (c0 (c0 r))).
Proof. destruct wide; reflexivity. Qed.
Lemma c11 l r : runs t 2 (CL (c1 (c1 l)) C r) (CL l C (c0 (c0 r))).
Proof. destruct wide; reflexivity. Qed.
Lemma c01 l r : runs t 4 (CL (c1 (c0 l)) C (c0 r)) (CR (c1 (c0 (c1 l))) A r).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma b1 l r : runs t 1 (CL (c1 l) B r) (CL l C (c0 r)).
Proof. destruct wide; reflexivity. Qed.
Lemma c0step l r : runs t 3 (CL (c0 l) C (c0 r)) (CL l J (V r)).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma bfold r : runs t 3 (CL nil B (V r)) (CR (c1 (c0 (c1 nil))) A r).
Proof. destruct wide,r; reflexivity. Qed.
Lemma a01 l r : runs t 2 (CR l A (c0 (c1 r))) (CL (c1 l) D (c1 r)).
Proof. destruct wide; reflexivity. Qed.
Lemma f1 l r : runs t 1 (CL (c1 l) F r) (CL l F (c0 r)).
Proof. destruct wide; reflexivity. Qed.
Lemma f00 l r : runs t 2 (CL (c0 l) F (c0 r)) (CR (c1 (c1 l)) A r).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma j0 r : runs t 2 (CL nil J r) (CR nil E (zeros (1+2*d) r)).
Proof. destruct wide,r; reflexivity. Qed.
Lemma j1 l r : runs t 1 (CL (c1 l) J r) (CL l D (c0 r)).
Proof. destruct wide; reflexivity. Qed.
Lemma e0 l r : runs t 1 (CR l E (c0 r)) (CR (c1 l) E r).
Proof. destruct wide,r; reflexivity. Qed.
Lemma e11 l r : runs t 5 (CR (c1 (c1 l)) E (c1 (c1 r))) (CL l D (V (R r))).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma e10 l r : runs t 2 (CR l E (c1 (c0 r))) (CR (c1 (c0 l)) Z r).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma d1 l r : runs t 1 (CL (c1 l) D r) (CL l D (c1 r)).
Proof. destruct wide; reflexivity. Qed.
Lemma d0 l r : runs t 1 (CL (c0 l) D r) (CR (c1 l) A r).
Proof. destruct wide,l,r; reflexivity. Qed.
Lemma scanA n l r : runs t (2*n) (CR l A (zeros (2*n) r)) (CR (ones (2*n) l) A r).
Proof.
  revert l. induction n; intros l; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  via (a00 l (zeros (2*n) r)).
  cbn [ones]. rewrite <- !c1_comm. last (IHn _). all:lia.
Qed.
Lemma scanC n l r : runs t (2*n) (CL (ones (2*n) l) C r) (CL l C (zeros (2*n) r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  via (c11 (ones (2*n) l) r).
  cbn [zeros]. rewrite <- !c0_comm. last (IHn _). all:lia.
Qed.
Lemma scanB n l r : runs t (2*n) (CL (ones (2*n) l) B r) (CL l B (zeros (2*n) r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  via (b11 (ones (2*n) l) r).
  cbn [zeros]. rewrite <- !c0_comm. last (IHn _). all:lia.
Qed.
Lemma scanF n l r : runs t n (CL (ones n l) F r) (CL l F (zeros n r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  via (f1 (ones n l) r). cbn [zeros]. rewrite <- c0_comm. last (IHn _). all:lia.
Qed.
Lemma scanD n l r : runs t n (CL (ones n l) D r) (CL l D (ones n r)).
Proof.
  revert r. induction n; intros r; [reflexivity|].
  via (d1 (ones n l) r). cbn [ones]. rewrite <- c1_comm. last (IHn _). all:lia.
Qed.
Lemma foldD n l r : runs t (n+1) (CL (ones n (c0 l)) D r) (CR (c1 l) A (ones n r)).
Proof.
  via (scanD n (c0 l) r). last (d0 _ _). all:reflexivity.
Qed.

Lemma inc j n z : runs t (ut n) (X j n (U z)) (X (S j) n z).
Proof.
  via (a11 (seg j n) z).
  via (scanC n (c1 (c0 (ones j nil))) (R z)).
  unfold R. rewrite c0_comm.
  via (c01 (ones j nil) (zeros (2*n) (c1 z))).
  last (scanA _ _ _). all:unfold ut; lia.
Qed.

Lemma scanE n l r : runs t n (CR l E (zeros n r)) (CR (ones n l) E r).
Proof.
  revert l. induction n; intros l; [reflexivity|].
  via (e0 l (zeros n r)). cbn [ones]. rewrite <- c1_comm. last (IHn _). all:lia.
Qed.

Lemma erase j n z : runs t (2*n+9) (X j n (V z))
  (CL (ones j nil) J (zeros (2*n+3) (c1 (c1 z)))).
Proof.
  unfold X,seg. via (a100 _ _). rewrite c1_comm.
  via (b1 _ _). via (scanC n (c0 (ones j nil)) _).
  replace (2*n+3) with (S (2*n+2)) by lia.
  cbn [zeros]. rewrite <- (zeros_cat (2*n) 2). cbn [zeros]. rewrite !c0_comm.
  last (c0step _ _). all:lia.
Qed.
Lemma pos j n z : runs t (2*n+j+11)
  (X (S j) n (V z))
  (CR (c1 nil) A (ones j (vs (n+2) (c1 (c1 z))))).
Proof.
  via (erase _ _ _). via (j1 (ones j nil) _).
  unfold vs. replace (2*(n+2)) with (S (2*n+3)) by lia.
  last (foldD j nil _). all:lia.
Qed.
Definition incs0 := any_incs0 _ inc.
Lemma base : call t 1 add2 pt1.
Proof.
  intros n z. via (pos 0 n z).
  via (scanA (n+2) (c1 nil) (c1 (c1 z))).
  last (inc 0 (n+2) z). all:unfold pt1,ut; lia.
Qed.
Lemma call_up j f p : call t j f p ->
  call t (S (S j)) (fun n => Nat.iter (n+2) f 0) (up j f p).
Proof.
  intros small n z. via (pos (S j) n z).
  via (incs0 j 0 (vs (n+2) (c1 (c1 z)))).
  via (calls _ j f p small (n+2) 0 (c1 (c1 z))).
  last (any_incs _ inc 2 j (Nat.iter (n+2) f 0) z).
  all:unfold up,ut; lia.
Qed.
Lemma chain b f p : call t b f p ->
  forall k, call t (2*k+b) (tower f k) (costs f p b k).
Proof.
  intros Hbase k. induction k; [exact Hbase|].
  replace (2*S k+b) with (S (S (2*k+b))) by lia. exact (call_up _ _ _ IHk).
Qed.
Lemma call_odd k : call t (2*k+1) (Odd k) (oddt k).
Proof. exact (chain _ _ _ base k). Qed.

(* Unlike Dune, F always folds on the separator, even at level zero. *)
Lemma merge j n z : runs t (rt n) (X j n (R z))
  (CR (ones (2*(n+2)+j) nil) A (c1 z)).
Proof.
  unfold X. rewrite seg_ones. via (a101 _ _).
  via (scanF (2*n+1) (c0 (ones j nil)) _).
  replace (zeros (2*n+1) (V (c1 z))) with (c0 (zeros (2*(n+1)) (c1 z)))
    by (change (V (c1 z)) with (zeros 2 (c1 z)); rewrite (zeros_cat (2*n+1) 2);
        replace (2*n+1+2) with (S (2*(n+1))) by lia; reflexivity).
  via (f00 _ _).
  replace (ones (2*(n+2)+j) nil) with (ones (2*(n+1)) (c1 (c1 (ones j nil))))
    by (change (c1 (c1 (ones j nil))) with (ones 2 (ones j nil));
        rewrite !ones_cat; f_equal; lia).
  last (scanA _ _ _). all:unfold rt; lia.
Qed.
Lemma merge_odd k n z : runs t (rt n) (X (2*k+1) n (R z)) (X 0 (n+k+2) z).
Proof.
  unfold X at 2. rewrite seg_ones.
  replace (2*(n+k+2)+1) with (2*(n+2)+(2*k+1)) by lia.
  apply merge.
Qed.
Lemma merge_even k n z : runs t (rt n) (X (2*k) n (R z)) (Y (n+k+2) z).
Proof.
  unfold Y. replace (2*(n+k+2)) with (2*(n+2)+2*k) by lia.
  apply merge.
Qed.
(* K0 chooses whether E starts two cells further left. It changes both
   diagonal indices by two and does not affect the positive-level chains. *)
Lemma launch a z : runs t (9*a+12+18*d)
  (CL nil J (zeros (a+2) (c1 (c1 z)))) (X (a+2*d) 0 (V (R z))).
Proof.
  via (j0 _). rewrite zeros_cat. via (scanE (1+2*d+(a+2)) nil _).
  replace (1+2*d+(a+2)) with (S (S (S (a+2*d)))) by lia.
  via (e11 _ _). via (foldD (S (a+2*d)) nil _).
  last (incs0 (a+2*d) 0 (V (R z))). all:unfold ut; lia.
Qed.
Lemma zero_call : call t 0 (baseD d) (baseT d).
Proof.
  intros n z. via (erase 0 n z).
  replace (2*n+3) with (2*n+1+2) by lia. via (launch (2*n+1) z).
  replace (2*n+1+2*d) with (2*(n+d)+1) by lia.
  via (call_odd (n+d) 0 (R z)).
  unfold baseD. replace (Odd (n+d) 0+n+d+2) with (Odd (n+d) 0+(n+d)+2) by lia.
  last (merge_odd _ _ _). all:unfold baseT; lia.
Qed.
Lemma even_call k : call t (2*k) (evenD d k) (evenT d k).
Proof.
  pose proof (chain _ _ _ zero_call k) as Hk.
  rewrite Nat.add_0_r in Hk. exact Hk.
Qed.
Lemma even_erase s z : runs t (2*s+6) (Y s (U z))
  (CL nil J (zeros (2*s+2) (c1 z))).
Proof.
  via (a11 _ _). via (scanC s nil _).
  rewrite <- (zeros_cat (2*s) 2). cbn [zeros]. rewrite !c0_comm.
  last (c0step nil _). all:lia.
Qed.
Lemma start s z : runs t (20*s+18+18*d) (Y s (U (U z)))
  (X (2*(s+d)) 0 (V (R z))).
Proof.
  via (even_erase s (U z)). replace (2*(s+d)) with (2*s+2*d) by lia.
  last (launch (2*s) z). all:lia.
Qed.
Lemma pair s z : runs t (time d s) (Y s (U (U z))) (Y (jump d s) z).
Proof.
  via (start s z). via (even_call (s+d) 0 (R z)).
  unfold jump. replace (evenD d (s+d) 0+s+d+2) with (evenD d (s+d) 0+(s+d)+2) by lia.
  last (merge_even _ _ _). all:unfold time; lia.
Qed.
Definition terminal d s z := CR (c1 (c0 (ones (2*s+3+2*d) nil))) Z z.
Lemma stop s z : runs t (4*s+13+2*d) (Y s (U (c0 z))) (terminal d s z).
Proof.
  via (even_erase _ _). via (j0 _). rewrite zeros_cat.
  replace (1+2*d+(2*s+2)) with (2*s+3+2*d) by lia.
  via (scanE _ nil _). last (e10 _ z). all:lia.
Qed.
Lemma terminal_score s z : score (terminal d s z) = 2*s+4+2*d+count z.
Proof.
  unfold terminal. rewrite scoreR. cbn [count]. rewrite count0,count_ones.
  cbn [count]. lia.
Qed.
Lemma expand s z : 0 < s ->
  runs t (6*s+9) (Y s (V z)) (Y 1 (ones (2*s+1) z)).
Proof.
  destruct s as [|s]; [lia|]. intros _.
  via (a100 _ _). via (scanB (S s) nil _).
  replace (zeros (2*S s) (c0 (c1 (c1 z)))) with (V (zeros (2*s) (R (c1 z))))
   by (replace (2*S s) with (S (S (2*s))) by lia; reflexivity).
  via (bfold _). via (scanA s _ _).
  via (a01 _ _).
  replace (c1 (ones (2*s) (c1 (c0 (c1 nil))))) with (ones (2*S s) (c0 (c1 nil)))
    by (rewrite c1_comm; replace (2*S s) with (S (S (2*s))) by lia; reflexivity).
  rewrite <- (ones_cat (2*S s) 1).
  unfold Y. rewrite <- c1_comm.
  last (foldD (2*S s) (c1 nil) (c1 (c1 z))). all:lia.
Qed.

Lemma blank_prefix : runs t 17 (blank G) (Y 2 nil).
Proof. destruct wide; reflexivity. Qed.
Lemma blank_program : runs t 38 (blank G) (Y 1 (ones 5 nil)).
Proof.
  change (runs t (17+(6*2+9)) (blank G) (Y 1 (ones (2*2+1) nil))).
  eapply cat; [exact blank_prefix|exact (expand 2 nil ltac:(lia))].
Qed.
Lemma blank_final : runs t (total d) (blank G) (terminal d (final d) nil).
Proof.
  unfold total,final,first.
  eapply cat; [|exact (stop _ nil)].
  eapply cat; [|exact (pair _ (U nil))].
  eapply cat; [exact blank_program|exact (pair 1 (ones 3 nil))].
Qed.
Theorem surge_blank : exists c, runs (normal wide) (total d) (blank A) c /\
  state c = Z /\ score c = result d.
Proof.
  exists (translate surgeID false (terminal d (final d) nil)).
  split; [exact (trans_run ident blank_final)|].
  split; [reflexivity|].
  rewrite trans_score,terminal_score. exact (Nat.add_0_r _).
Qed.
End Run.

Theorem surge_left : exists c, runs surgeN (total 1) (blank A) c /\
  state c = Z /\ score c = result 1.
Proof. exact (surge_blank true). Qed.
Theorem surge_right : exists c, runs surgeRN (total 0) (blank A) c /\
  state c = Z /\ score c = result 0.
Proof. exact (surge_blank false). Qed.

Lemma fast_base d : fast 2 (baseD d).
Proof. unfold fast,baseD. intros. lia. Qed.
Lemma dom_base d : dominates 0 (baseD d) Fw.
Proof.
  intros x v Hv. unfold baseD.
  destruct (Nat.eq_dec (v+d) 0) as [Hz|Hz].
  - assert (x=0) by lia. subst x. rewrite Hz. cbn. lia.
  - pose proof (odd_diag x (v+d) 0 ltac:(lia)). lia.
Qed.
Lemma dom_even d i : dominates 0 (evenD d i) (FwN i).
Proof. apply tower_dom; [apply fast_base|apply dom_base]. Qed.
Lemma diag_even d x i n : x < i -> 2*Fww x <= evenD d i n.
Proof. apply tower_diag; [apply fast_base|exact Fw_fast|apply dom_base]. Qed.
Lemma diag_jump d x s : x < s+d -> 2*Fww x+2 <= jump d s.
Proof. intros Hs. unfold jump. pose proof (diag_even d x (s+d) 0 Hs). lia. Qed.
Lemma size d : result d < total d.
Proof. unfold result,total. lia. Qed.
Lemma simple n a b c : n <= n+a+b+c.
Proof. lia. Qed.
Lemma double f g : dominates 0 f g -> forall x n, 2*x <= n -> 2*g x <= f n.
Proof. intros Hf x n Hn. pose proof (Hf x n ltac:(lia)). lia. Qed.

(* The first jump of the left-moving K0 table. *)
Lemma seed_left : 2*Fw 7 <= evenD 1 1 0.
Proof.
  change (2*Fw 7 <= Odd 8 0+7+1+2).
  eapply Nat.le_trans; [exact (odd_diag 7 8 0 ltac:(lia))|apply simple].
Qed.
Lemma at_zero f i : tower f (S i) 0 = tower f i (tower f i 0).
Proof. reflexivity. Qed.
Lemma at_zero_le f i n : n <= tower f i (tower f i 0) -> n <= tower f (S i) 0.
Proof. rewrite at_zero. auto. Qed.
Lemma first_step d n : n <= evenD d d (evenD d d 0) -> n <= first d.
Proof.
  intros H. unfold first,jump.
  eapply Nat.le_trans; [|apply simple].
  exact (at_zero_le (baseD d) d n H).
Qed.
Lemma first_left : 2*FwN 1 (Fw 7) <= first 1.
Proof.
  pose proof (double (evenD 1 1) (FwN 1) (dom_even 1 1) (Fw 7) (evenD 1 1 0) seed_left) as HA.
  exact (first_step 1 (2*FwN 1 (Fw 7)) HA).
Qed.

(* The right-moving K0 also crosses a large numerical threshold. *)
Lemma odd_step i n : n <= Odd i (Odd i 0) -> n <= Odd (S i) 0.
Proof. exact (at_zero_le add2 i n). Qed.
Lemma odd_dom i : dominates 0 (Odd i) (Fin i).
Proof. exact (tower_dom _ _ odd_base_fast odd_base_dom i). Qed.
Lemma seed_right : 14 <= Odd 3 0.
Proof. exact (odd_step 2 14 (odd_fast 2 (Odd 2 0))). Qed.
Lemma first_right : 2*Fin 3 7 <= first 0.
Proof.
  apply (first_step 0).
  change (2*Fin 3 7 <= Odd 4 0+4+0+2).
  eapply Nat.le_trans; [|apply simple].
  exact (odd_step 3 _ (double (Odd 3) (Fin 3) (odd_dom 3) 7 (Odd 3 0) seed_right)).
Qed.
Lemma double_enough n : n <= 2*n.
Proof. lia. Qed.
Lemma uniform_first w : 2*Fin 3 7 <= first (digit w).
Proof.
  destruct w; [|exact first_right].
  eapply Nat.le_trans; [|exact first_left].
  apply Nat.mul_le_mono_l. eapply Nat.le_trans; [apply Fin3_Fw; lia|].
  exact (Nat.le_trans _ _ _ (Nat.le_add_r (Fw 7) 1) (rise_fast Fw 1 Fw_fast (Fw 7))).
Qed.
Lemma small_to_big x : x <= 2^24 -> x < 2*Fin 3 7.
Proof.
  intros Hx. eapply Nat.le_lt_trans; [exact Hx|].
  eapply Nat.lt_le_trans; [exact (fin3 7 ltac:(lia))|apply double_enough].
Qed.
Lemma second d x : x < first d+d -> 2*Fww x+2 <= final d.
Proof. apply diag_jump. Qed.
Lemma final_score d x : x < first d+d -> Fww x < result d.
Proof. intros Hx. pose proof (second d x Hx). unfold result. lia. Qed.
Theorem surge_bound w x : x <= 2^24 -> Fww x < result (digit w).
Proof.
  intros Hx. apply final_score. eapply Nat.lt_le_trans; [|apply Nat.le_add_r].
  exact (Nat.lt_le_trans _ _ _ (small_to_big _ Hx) (uniform_first w)).
Qed.
Lemma first64 x : x <= 64 -> x <= 2^24.
Proof.
  intros Hx. change (x <= 2^6) in Hx.
  eapply Nat.le_trans; [exact Hx|apply Nat.pow_le_mono_r; lia].
Qed.
Theorem surge_left_lower x : x <= 64 -> Fww x < result 1.
Proof. intros Hx. exact (surge_bound true x (first64 x Hx)). Qed.
Theorem surge_right_lower x : x <= 64 -> Fww x < result 0.
Proof. intros Hx. exact (surge_bound false x (first64 x Hx)). Qed.

(* Compare both the values and the physical costs.  The induction
   establishes this for a pair of towers, not merely the two calls. *)
Definition compare (f p g q:nat->nat) : Prop :=
  forall x y, x <= y -> f x <= g y /\ p x <= q y.
Lemma compare_iter f p g q : compare f p g q -> forall k n m, n <= m ->
    Nat.iter k f n <= Nat.iter k g m /\ spent f p k n <= spent g q k m.
Proof.
  intros Cmp k n m Hnm. induction k.
  - split; [exact Hnm|apply Nat.le_refl].
  - destruct IHk as [Hi Hp].
    destruct (Cmp _ _ Hi) as [Hs Hq].
    split; [exact Hs|cbn [spent]; lia].
Qed.
Lemma spent_le f p k l x : k <= l -> spent f p k x <= spent f p l x.
Proof. intros H. induction H; [lia|cbn [spent]; lia]. Qed.
Lemma compare_lift f p g q j :
  fast 2 g -> compare f p g q ->
  compare (fun n => Nat.iter (n+2) f 0) (up j f p)
          (fun n => Nat.iter (n+2) g 0) (up j g q).
Proof.
  intros Hg Cmp x y Hxy.
  destruct (compare_iter _ _ _ _ Cmp (x+2) 0 0 ltac:(lia)) as [Hi Hp].
  pose proof (iter_rank _ _ (x+2) (y+2) 0 Hg ltac:(lia)).
  pose proof (spent_le g q (x+2) (y+2) 0 ltac:(lia)).
  split; unfold up; lia.
Qed.
Lemma compare_towers f p g q b : fast 2 g -> compare f p g q -> forall i,
  compare (tower f i) (costs f p b i) (tower g i) (costs g q b i).
Proof.
  intros Hg Hc i. induction i; [exact Hc|].
  exact (compare_lift _ _ _ _ (2*i+b) (tower_fast _ i Hg) IHi).
Qed.
Lemma compare_next f p j : fast 2 f -> compare f p f p -> forall x,
   f x <= Nat.iter (x+2) f 0 /\ p x <= up j f p x.
Proof.
  intros Hf Hc x. unfold up. replace (x+2) with (S (x+1)) by lia.
  pose proof (iter_fast _ _ (x+1) 0 Hf).
  destruct (Hc x (Nat.iter (x+1) f 0) ltac:(lia)) as [Hv Ht].
  split; [exact Hv|cbn [spent]; lia].
Qed.
Lemma compare_rank f p b : fast 2 f -> compare f p f p -> forall i j x, i <= j ->
  tower f i x <= tower f j x /\ costs f p b i x <= costs f p b j x.
Proof.
  intros Hf Hc i j x Hij. induction Hij; [lia|].
  destruct (compare_next _ _ (2*m+b) (tower_fast _ m Hf)
     (compare_towers _ _ _ _ b Hf Hc m) x) as [H1 H2].
  split; [eapply Nat.le_trans; [exact (proj1 IHHij)|exact H1]|
          eapply Nat.le_trans; [exact (proj2 IHHij)|exact H2]].
Qed.
Lemma compare_all f p g q b : fast 2 g -> compare g q g q -> compare f p g q ->
   forall i j, i <= j -> compare (tower f i) (costs f p b i) (tower g j) (costs g q b j).
Proof.
  intros Hg Cs Cfg i j Hij x y Hxy.
  pose proof (compare_towers _ _ _ _ b Hg Cfg i _ _ Hxy).
  pose proof (compare_rank _ _ b Hg Cs i j y Hij). lia.
Qed.
Lemma odd_compare i j : i <= j -> compare (Odd i) (oddt i) (Odd j) (oddt j).
Proof.
  assert (Cs : compare add2 pt1 add2 pt1)
    by (unfold compare,add2,pt1; intros; lia).
  exact (compare_all _ _ _ _ 1 odd_base_fast Cs Cs i j).
Qed.
Lemma base_compare d e : d <= e -> compare (baseD d) (baseT d) (baseD e) (baseT e).
Proof.
  intros Hde x y Hxy. unfold baseD,baseT,rt.
  pose proof (odd_compare (x+d) (y+e) ltac:(lia) 0 0 ltac:(lia)). lia.
Qed.
Lemma even_compare d e i j : d <= e -> i <= j ->
  compare (evenD d i) (evenT d i) (evenD e j) (evenT e j).
Proof.
  intros Hde. exact (compare_all _ _ _ _ 0 (fast_base e)
      (base_compare e e ltac:(lia)) (base_compare d e Hde) i j).
Qed.
Lemma jump_compare d e x y : d < e -> x <= y ->
   jump d x < jump e y /\ time d x < time e y.
Proof.
  intros Hde Hxy.
  pose proof (even_compare d e (x+d) (y+e) ltac:(lia) ltac:(lia) 0 0 ltac:(lia)).
  unfold jump,time,rt. lia.
Qed.
Lemma larger d e : d < e -> result d < result e /\ total d < total e.
Proof.
  intros Hde.
  destruct (jump_compare d e 1 1 Hde ltac:(lia)) as [H1 Ht1].
  fold (first d) (first e) in H1.
  destruct (jump_compare d e (first d) (first e) Hde ltac:(lia)) as [H2 Ht2].
  fold (final d) (final e) in H2.
  unfold result,total. lia.
Qed.
Theorem surge_stronger : result 0 < result 1 /\ total 0 < total 1.
Proof. exact (larger 0 1 ltac:(lia)). Qed.
Print Assumptions surge_left.
Print Assumptions surge_right.
Print Assumptions first_left.
Print Assumptions first_right.
Print Assumptions second.
Print Assumptions surge_bound.
Print Assumptions surge_left_lower.
Print Assumptions surge_right_lower.
Print Assumptions size.
Print Assumptions surge_stronger.
