From Wide Require Gap Results.
From Jet Require Compare.
From Loom Require Export Prices.

(* Compare the actual two different iterations.  Flare applies the lower
   level n+1 times, Loom does so n+2 times and starts its odd rank higher. *)
Definition ordered (a b:nat->nat) := forall n m, n<=m -> a n<=b m.
Lemma iter_order a b : ordered a b -> fast 2 b -> forall i j n m,
 i<=j -> n<=m -> Nat.iter i a n<=Nat.iter j b m.
Proof.
 intros H F i j n m ij nm.
 eapply Nat.le_trans;[|exact (iter_rank _ _ i j m F ij)].
 induction i. exact nm. apply H. apply IHi. lia.
Qed.
Lemma chain_order f g : ordered f g -> fast 2 g -> forall j i,
 i<=j -> ordered (W13.Return.chain f i) (tower g j).
Proof.
 intros H F j. induction j as [|j IH].
 - intros [|i] h; [exact H|lia].
 - intros [|i] h n m e.
   + change (f n<=Nat.iter (m+2) (tower g j) 0).
     replace (m+2) with (S(m+1)) by lia.
     apply (IH 0 ltac:(lia) n (Nat.iter (m+1) (tower g j) 0)).
     pose proof (iter_fast _ _ (m+1) 0 (tower_fast _ j F)). lia.
   + rewrite W13.Return.next. unfold W13.Return.value.
     exact (iter_order _ _ (IH i ltac:(lia)) (tower_fast _ j F)
                    (S n) (m+2) 0 0 ltac:(lia) (Nat.le_refl _)).
Qed.
Lemma down_order f g h u : ordered f g -> fast 2 g -> ordered h u ->
 forall j i, i<=j -> ordered (W13.Return.down f h i) (down g u j).
Proof.
 intros H F E j. induction j as [|j IH].
 - intros [|i] a; [exact E|lia].
 - intros [|i] a n m b.
   + apply (IH 0 ltac:(lia) n (tower g (S j) m)).
     pose proof (tower_fast _ (S j) F m). lia.
   + apply (IH i ltac:(lia) (W13.Return.value f i n) (tower g (S j) m)).
     exact (chain_order _ _ H F (S j) (S i) a n m b).
Qed.
Lemma diag_order : ordered W13.Return.diag diag.
Proof.
 assert (d:ordered add2 add2) by (unfold ordered,add2;intros;lia).
 intros n m h.
 exact (down_order _ _ _ _ d odd_base_fast d (S m) n ltac:(lia) 0 0 (Nat.le_refl _)).
Qed.
Lemma descent_order i j : i<=j -> W13.Rounds.descend i<=descent j.
Proof.
 intro H.
 exact (down_order _ _ W13.Rounds.idle idle diag_order strong
              (fun n m nm=>nm) j i H 0 0 (Nat.le_refl _)).
Qed.
Local Opaque Gap.level turn seed13.
Lemma pass_levels k : Gap.level k <= Nat.iter (S k) turn seed13.
Proof.
 induction k as [|k IH].
 - rewrite Gap.at_index,Gap.idx_zero. exact (descent_order 3 (seed13+3) ltac:(lia)).
 - rewrite (Gap.at_index (S k)),Gap.at_next.
   exact (descent_order (S (Gap.level k)) (Nat.iter (S k) turn seed13+3) ltac:(lia)).
Qed.

(* Account for every 00 delay, even on the two unequal blank starts. *)
Lemma first14 i : W14.Rounds.first_fee i <= W13.Rounds.first_fee i +2.
Proof.
 pose proof (Jet.Compare.saved_first i).
 change (W14.Rounds.first_fee i+2*W14.Rounds.descend i<=W13.Rounds.first_fee i+2) in H.
 lia.
Qed.
Lemma last14 i : W14.Rounds.last_fee i <= W13.Rounds.last_fee i +2.
Proof.
 pose proof (Jet.Compare.saved_second i).
 change (W14.Rounds.last_fee i+2*W14.Rounds.descend i<=W13.Rounds.last_fee i+2) in H.
 lia.
Qed.
Definition after i := S (W13.Rounds.descend i).
Lemma w13_fee k i : W13.Rounds.fee (S k) i =
 W13.Rounds.first_fee i+W13.Rounds.fee k (after i).
Proof.
 unfold W13.Rounds.fee. rewrite W13.Rounds.step_cost,W13.Rounds.step_index,<-Nat.add_assoc.
 reflexivity.
Qed.
Lemma w14_fee k i : W14.Rounds.fee (S k) i =
 W14.Rounds.first_fee i+W14.Rounds.fee k (after i).
Proof.
 unfold W14.Rounds.fee. rewrite W14.Rounds.step_cost,W14.Rounds.step_index,<-Nat.add_assoc.
 reflexivity.
Qed.
Local Opaque W14.Rounds.first_fee W13.Rounds.first_fee.
Local Opaque after.
Lemma charge_all k : forall i,
 W14.Rounds.fee k i<=W13.Rounds.fee k i+2*(k+1).
Proof.
 induction k;intro i.
 - unfold W14.Rounds.fee, W13.Rounds.fee. exact (last14 i).
 - rewrite w14_fee,w13_fee. pose proof (first14 i). specialize (IHk (after i)). lia.
Qed.
Local Opaque W14.Rounds.fee W13.Rounds.fee.
Lemma fee_ceil : W14.Rounds.duration<=Gap.finish_time 10+82.
Proof.
 rewrite <-(Wide.Results.fee13 10).
 unfold W14.Rounds.duration.
 pose proof (charge_all 10 3). lia.
Qed.
Local Opaque Fww W14.Rounds.duration Gap.finish_time.
Lemma budget14 : W14.Rounds.duration<Gap.level 11.
Proof.
 pose proof fee_ceil. pose proof (Gap.under_previous 10).
 pose proof (Gap.following 10). pose proof (Gap.levels_large 10).
 pose proof (Fww_mono (Gap.level 10-2) (Gap.level 10-1) ltac:(lia)).
 pose proof (twice_big (Gap.level 10-2)). lia.
Qed.
Lemma ahead : W14.Rounds.duration<Nat.iter 12 turn seed13.
Proof. exact (Nat.lt_le_trans _ _ _ budget14 (pass_levels 11)). Qed.
Print Assumptions pass_levels.
Print Assumptions ahead.

Local Opaque Fw turns13 turns14 seed14 time13 value14.
Lemma safe13 : W14.Rounds.duration < value13.
Proof.
 eapply Nat.lt_le_trans;[exact ahead|]. unfold value13.
 exact (iter_rank _ 2 12 turns13 seed13 grow ltac:(pose proof lots13;lia)).
Qed.
Lemma from14 :
 4*Nat.iter (omega 6) twice W14.Rounds.duration+8<=score13.
Proof.
 assert (a:2*Nat.iter (omega 6) twice W14.Rounds.duration<=value13).
 { eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l.
     eapply Nat.le_trans.
     + exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono (omega 6) _ _ (Nat.lt_le_incl _ _ ahead)).
     + exact (iter_rank _ _ (omega 6) (S(Fw 6)) _ Fww_fast ltac:(pose proof (below_omega 6);lia)).
   - unfold value13.
     assert (e:exists k,turns13=k+12) by
       (exists (turns13-12);pose proof lots13;lia).
     destruct e as [k e]. rewrite e,iter_cat.
     apply full;[lia|pose proof lots13;lia]. }
 unfold score13. lia.
Qed.
Lemma spare14 : S(Fw (Fw 6))+(2*turns13+2)+1<=turns14.
Proof.
 pose proof first_bound. pose proof enough. pose proof ratio.
 pose proof size13. pose proof size14. pose proof many_seeds. lia.
Qed.
Lemma cross14 :
 4*Nat.iter (omega (omega 6)) twice time13+7<=score14.
Proof.
 pose proof spare14.
 assert (h:exists k,turns14=S k) by (destruct turns14;[lia|eauto]).
 destruct h as [k e].
 assert (d:2*Nat.iter (omega (omega 6)) twice time13<=value14).
 { rewrite (remove_first k e).
   eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l.
     eapply Nat.le_trans.
     + exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono (omega (omega 6)) _ _ limit13).
     + apply (iter_rank _ _ _ (S(Fw (Fw 6))) _ Fww_fast).
       pose proof (below_omega (omega 6)). pose proof (Fw_mono _ _ (below_omega 6)). lia.
   - rewrite <-iter_cat. change (2*Nat.iter (S (Fw (Fw 6)+(2*turns13+2))) Fww seed14<=Nat.iter k turn seed14).
     apply full;lia. }
 unfold score14. lia.
Qed.
Print Assumptions safe13.
Print Assumptions from14.
Print Assumptions cross14.
