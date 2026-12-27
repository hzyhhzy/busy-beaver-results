From Loom Require Export Growth.

Local Opaque Fw Fww turn seed13 seed14 turns13 turns14.
Definition wiki_once x := Nat.iter x Wiki.Scale.twice x.
Lemma rise_t k m n x : x<=n -> k<=m ->
  Nat.iter k Fww x <= Nat.iter m turn n.
Proof.
 intros H h. eapply Nat.le_trans;[|exact (iter_rank _ _ k m n grow h)].
 clear h. induction k as [|k IH];[exact H|].
 change (Fww (Nat.iter k Fww x)<=turn (Nat.iter k turn n)).
 pose proof (turn_large (Nat.iter k turn n) (Nat.iter k Fww x) ltac:(lia)). lia.
Qed.
Lemma full k m n x : x<=n -> S k<=m ->
 2*Nat.iter (S k) Fww x <= Nat.iter m turn n.
Proof.
 intros H h. destruct m as [|m]; [lia|].
 pose proof (rise_t k m n x H ltac:(lia)).
 exact (turn_large (Nat.iter m turn n) (Nat.iter k Fww x) ltac:(lia)).
Qed.
Lemma next_wiki x y : x<=y -> wiki_once x<=Nat.iter (S y) Fww y.
Proof.
 intro h. eapply Nat.le_trans;[|exact (iter_rank _ _ x (S y) y Fww_fast ltac:(lia))].
 exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono x x y h).
Qed.
Lemma lots13 : Fw 6 + 60 <= turns13.
Proof. pose proof size13. pose proof first_bound. pose proof enough. lia. Qed.
Lemma lots14 : Fw (Fw 6)+60<=turns14.
Proof.
 pose proof size14. pose proof many_seeds.
 pose proof (Fw_big (Fw 6)). pose proof enough. lia.
Qed.
Lemma much_more : 2*turns13+2*seed13+100<=turns14.
Proof.
 pose proof ratio. pose proof size13. pose proof size14. lia.
Qed.
Lemma top13 x : x<=Fw 6 -> 2*wiki_once x<=value13.
Proof.
 intro h. eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact (next_wiki _ _ h)|].
 apply full;[pose proof first_bound;lia|pose proof lots13;lia].
Qed.
Local Transparent seed14 turn.
Lemma turn0 : turn 0 = seed14.
Proof. unfold turn,seed14;reflexivity. Qed.
Local Opaque seed14 turn.
Lemma from_seed14 k : Nat.iter (S k) turn 0=Nat.iter k turn seed14.
Proof. rewrite <-turn0,iter_shift. reflexivity. Qed.
Lemma top14 x : x<=Fw (Fw 6) -> 2*wiki_once x<=value14.
Proof.
 intro h. eapply Nat.le_trans;[apply Nat.mul_le_mono_l;exact (next_wiki _ _ h)|].
 unfold value14.
 assert (e:exists k,turns14=S k) by (pose proof lots14;destruct turns14;[lia|eauto]).
 destruct e as [k e]. rewrite e,from_seed14. apply full.
 - pose proof many_seeds. lia.
 - pose proof lots14. lia.
Qed.
Local Opaque value13 value14 wiki_once omega.
Lemma wiki13 : 4*wiki_once (omega 6)+8<=score13.
Proof. pose proof (top13 _ (below_omega 6)). unfold score13. lia. Qed.
Lemma wiki14 : 4*wiki_once (omega (omega 6))+7<=score14.
Proof.
 pose proof (Nat.le_trans _ _ _ (below_omega (omega 6)) (Fw_mono _ _ (below_omega 6))).
 pose proof (top14 _ H). unfold score14. lia.
Qed.
Lemma numeric13 : 4*wiki_once (2^22)+8<=score13.
Proof. pose proof (top13 _ finite_big). unfold score13. lia. Qed.
Print Assumptions wiki13.
Print Assumptions wiki14.
Print Assumptions numeric13.
