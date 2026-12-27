From Cord Require Export Blank.

Lemma batch1 : first=width (Braid.Paths.count0 seed).
Proof. reflexivity. Qed.
Lemma batch2 : second=width (S(Braid.Paths.count0 first)).
Proof. reflexivity. Qed.
Lemma batch3 : third=width (S(S(Braid.Paths.count0 second))).
Proof. reflexivity. Qed.
Lemma batch4 : final=width (Braid.Paths.count0 third).
Proof. reflexivity. Qed.
Local Opaque width rise seed Fww Fw first second third final.
Lemma increase n i j x : n=width i -> Braid.Paths.count0 n<=j -> 2*x+2<=n ->
 2*rise Fww 1 x+2<=width j.
Proof.
 intros e h u. eapply Nat.le_trans;[exact (last_amp _ _ _ e u)|].
 exact (lifted _ _ h).
Qed.
Lemma first_large : 2*rise Fww 1 (Fw 6)+2<=first.
Proof. rewrite batch1. exact (increase _ _ _ _ batch0 (Nat.le_refl _) start_growth). Qed.
Lemma second_large : 2*Nat.iter 2 (rise Fww 1) (Fw 6)+2<=second.
Proof. rewrite batch2. exact (increase _ _ _ _ batch1 (Nat.le_succ_diag_r _) first_large). Qed.
Lemma third_large : 2*Nat.iter 3 (rise Fww 1) (Fw 6)+2<=third.
Proof. rewrite batch3. exact (increase _ _ (S(S(Braid.Paths.count0 second))) _ batch2 ltac:(lia) second_large). Qed.
Lemma fourth : 2*Nat.iter 4 (rise Fww 1) (Fw 6)+2<=final.
Proof. rewrite batch4. exact (increase _ _ _ _ batch3 (Nat.le_refl _) third_large). Qed.
Local Opaque wiki_once omega.
Lemma plain : 4*Nat.iter 4 wiki_once (omega 6)+10<=points.
Proof.
 pose proof fourth. pose proof (Weave.Gap.below_many 4 _ _ (below_omega 6)).
 unfold points. lia.
Qed.
Print Assumptions fourth.
Print Assumptions plain.
