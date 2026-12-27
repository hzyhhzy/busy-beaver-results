From Horn Require Export Limit.

Local Opaque Fww Net.total.
Lemma iterate k x : 8<=x -> 9<=k ->
 rise Fww k Net.total<=rise Fww (S k) x.
Proof.
 intros a b.
 assert (h: Net.total<=rise Fww k x).
 { eapply Nat.le_trans;[exact bound|].
   eapply Nat.le_trans;[exact (rise_rank Fww 9 k 8 Fww_fast b)|].
   exact (rise_mono _ Fww_fast Fww_mono k _ _ a). }
 eapply Nat.le_trans;[|exact (iter_rank _ 1 2 (x+1) x (rise_fast Fww k Fww_fast) ltac:(lia))].
 exact (rise_mono _ Fww_fast Fww_mono k _ _ h).
Qed.
Local Opaque rise rank twice.
Lemma repeated x : 8<=x ->
 rise Fww (2*x+1) Net.total<=rise Fww (2*x+2) x.
Proof.
 intro h. replace (2*x+2) with (S(2*x+1)) by lia.
 exact (iterate (2*x+1) x h ltac:(lia)).
Qed.
Lemma relative x : 8<=x ->
 rank twice (2*x+1) Net.total<=rise Fww (2*x+2) x.
Proof.
 intro h. exact (Nat.le_trans _ _ _ (Height.below (2*x+1) Net.total Net.total (Nat.le_refl _)) (repeated _ h)).
Qed.
Lemma past x : 8<=x -> Net.total<rise Fww (2*x+2) x.
Proof.
 intro h. pose proof (repeated _ h).
 pose proof (rise_fast _ (2*x+1) Fww_fast Net.total). lia.
Qed.
Lemma diagonal x : 8<=x ->
 rank twice x x<=rise Fww (2*x+2) x.
Proof.
 intro h. eapply Nat.le_trans;[exact (Height.below x x x (Nat.le_refl _))|].
 exact (rise_rank _ x (2*x+2) x Fww_fast ltac:(lia)).
Qed.
Print Assumptions repeated.
Print Assumptions relative.
Print Assumptions past.
Print Assumptions diagonal.
