From Spool Require Export Results.
From Coil Require Export Blank.

Lemma down_index f g n : fast 2 f -> mono g ->
 mono (fun i=>down f g i n).
Proof.
 intros hf hg i j h. induction h as [|j e IH];[lia|].
 eapply Nat.le_trans;[exact IH|].
 eapply (Spool.Gap.down_mono _ _ hf hg j).
 pose proof (tower_fast f (S j) hf n). lia.
Qed.
Lemma diagonal_mono : mono diag3.
Proof.
 intros n m h. exact (down_index _ add3 0 odd_base_fast
    (ltac:(intros a b e;unfold add3;lia)) (S n) (S m) ltac:(lia)).
Qed.
Lemma fast3 : fast 2 diag3.
Proof. intro n. rewrite plus_one. pose proof (Loom.Growth.strong n). lia. Qed.
Lemma powered_mono f : fast 2 f -> mono f -> forall i,mono (tower f i).
Proof.
 intros h m [|i];[exact m|]. intros n k hnk.
 exact (iter_rank _ _ (n+2) (k+2) 0 (tower_fast _ i h) ltac:(lia)).
Qed.
Lemma power_ge i n : tower Steps.diag i n <=tower diag3 i n.
Proof.
 revert n. induction i as [|i IH];intro n.
 - change (Steps.diag n<=diag3 n). rewrite plus_one. lia.
 - exact (below_it _ _ IH (powered_mono _ fast3 diagonal_mono i)
          (n+2) 0 0 (Nat.le_refl _)).
Qed.
Lemma down_ge i n : down Steps.diag idle i n<=down diag3 idle i n.
Proof.
 revert n. induction i as [|i IH];intro n;[reflexivity|].
 eapply Nat.le_trans;[exact (IH (tower Steps.diag (S i) n))|].
 exact (Spool.Gap.down_mono _ idle fast3 (fun a b e=>e) i _ _ (power_ge (S i) n)).
Qed.
Lemma desc_mono : mono descend.
Proof. exact (down_index _ idle 0 fast3 (fun a b e=>e)). Qed.
Lemma phase_mono : mono phase.
Proof. intros n m e. apply desc_mono. lia. Qed.
Lemma old_incl n : turn n<=phase n.
Proof.
 eapply Nat.le_trans;[exact (down_ge (n+3) 0)|].
 exact (desc_mono (n+3) (n+4) ltac:(lia)).
Qed.
Lemma larger n x : x<=n+2 -> 2*Fww x<=phase n.
Proof.
 intro h. exact (Nat.le_trans _ _ _ (turn_large n x h) (old_incl n)).
Qed.
Lemma fourfold n : 4*n+2<=phase n.
Proof. exact (Nat.le_trans _ _ _ (Spool.Gap.times4 n) (old_incl n)). Qed.
Lemma phase_fast : fast 2 phase.
Proof. intro n. pose proof (fourfold n). lia. Qed.
Lemma old_seed : Spool.Tables.seed<=seed.
Proof. exact (down_ge 2 0). Qed.
Local Opaque Steps.diag.
Lemma seed_factor : 16*seed13+60<=Spool.Tables.seed.
Proof.
 change (16*seed13+60<=Nat.iter (tower Steps.diag 2 0+2) Steps.diag 0).
 rewrite iter_cat.
 change (16*seed13+60<=Nat.iter (tower Steps.diag 2 0) Steps.diag seed13).
 eapply Nat.le_trans;[|exact (iter_rank _ _ 4 (tower Steps.diag 2 0) seed13 Loom.Growth.strong
         ltac:(pose proof (tower_start _ 2 Loom.Growth.strong);lia))].
 pose proof (step_double seed13).
 pose proof (step_double (Steps.diag seed13)).
 pose proof (step_double (Steps.diag (Steps.diag seed13))).
 pose proof (step_double (Steps.diag (Steps.diag (Steps.diag seed13)))).
 change (16*seed13+60<=Steps.diag (Steps.diag (Steps.diag (Steps.diag seed13)))). lia.
Qed.

Local Opaque seed13 Spool.Tables.seed seed phase Fw Fww.
Lemma base_large : 32*Fw 6+60<=seed.
Proof. pose proof first_bound. pose proof seed_factor. pose proof old_seed. lia. Qed.
Lemma seed_large : 128<=seed.
Proof. pose proof base_large. pose proof enough. lia. Qed.
Lemma included i : Nat.iter i turn Spool.Tables.seed<=Nat.iter i phase seed.
Proof. exact (below_it _ _ old_incl phase_mono i _ _ old_seed). Qed.
Lemma lift i j : i<=j -> Nat.iter i phase seed<=Nat.iter j phase seed.
Proof. apply (iter_rank _ 2);exact phase_fast. Qed.
Lemma gain4 i j : S i<=j -> 4*Nat.iter i turn Spool.Tables.seed+2<=Nat.iter j phase seed.
Proof.
 intro h. eapply Nat.le_trans;[|exact (lift _ _ h)].
 pose proof (fourfold (Nat.iter i phase seed)). pose proof (included i).
 change (4*Nat.iter i turn Spool.Tables.seed+2<=phase (Nat.iter i phase seed)). lia.
Qed.
Lemma counts i : 4*i+80<=Nat.iter i phase seed.
Proof.
 induction i;[pose proof seed_large;change (80<=seed);lia|].
 change (4*S i+80<=phase (Nat.iter i phase seed)).
 pose proof (fourfold (Nat.iter i phase seed)). lia.
Qed.
Lemma reach k j x : x<=Nat.iter k phase seed -> S(S x)+k<=j ->
 4*wiki_once x<=Nat.iter j phase seed.
Proof.
 intros h e. eapply Nat.le_trans;[|exact (lift _ _ e)].
 rewrite iter_cat.
 pose proof (below_it _ _ (fun y=>below_twice y y (Nat.le_refl y)) Fww_mono x _ _ h).
 assert (g0:forall y,Fww y<=phase y) by (intro y;pose proof (larger y y ltac:(lia));lia).
 pose proof (below_it _ _ g0 phase_mono x (Nat.iter k phase seed) _ (Nat.le_refl _)) as r.
 pose proof (fourfold (Nat.iter x phase (Nat.iter k phase seed))) as g.
 pose proof (fourfold (phase (Nat.iter x phase (Nat.iter k phase seed)))) as a.
 change (4*Nat.iter x twice x<=phase (phase (Nat.iter x phase (Nat.iter k phase seed)))). lia.
Qed.
Print Assumptions old_incl.
Print Assumptions old_seed.
Print Assumptions base_large.
Print Assumptions reach.
