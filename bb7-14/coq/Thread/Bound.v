From Thread Require Export Boot.

Lemma regular i :
 fee i 11 + 2*level i<= W13.Rounds.first_fee (index i)+2.
Proof.
 pose proof (Helix.Bound.price_compare (index i) 11 11) as e.
 change (fee i 11+2*level i+11<=W13.Rounds.first_fee (index i)+2+11) in e. lia.
Qed.
Lemma last_price i :
 fee i 9 +2*level i<= W13.Rounds.last_fee (index i)+2.
Proof.
 pose proof (Helix.Bound.price_compare (index i) 9 9) as e.
 change (fee i 9+2*level i+9<=W13.Rounds.last_fee (index i)+2+9) in e. lia.
Qed.
Local Opaque level index fee before W13.Rounds.first_fee W13.Rounds.last_fee.
Lemma cheap : duration<finish_time 6.
Proof.
 unfold duration,finish_time.
 pose proof (before_step 5). pose proof (before_step 4).
 pose proof (before_step 3). pose proof (before_step 2).
 pose proof (before_step 1). pose proof (before_step 0). pose proof start_fee.
 pose proof (regular 0). pose proof (regular 1). pose proof (regular 2).
 pose proof (regular 3). pose proof (regular 4). pose proof (regular 5).
 pose proof (last_price 6). pose proof (levels_large 6). lia.
Qed.
Local Opaque Helix.Boot.duration W13.Rounds.duration W14.Rounds.credit duration finish_time.
Lemma from_helix :
 4*Wiki.Scale.twice Helix.Boot.duration+9<=points.
Proof.
 assert (h:Helix.Boot.duration+1<=level 5).
 { pose proof Helix.Bound.cheap. pose proof (takes_all 4). lia. }
 pose proof (many2 _ _ h 0).
 change (2*Wiki.Scale.twice Helix.Boot.duration+2<=level 6) in H.
 unfold points. lia.
Qed.
Lemma from_13 :
 4*Wiki.Scale.plus (level 5-2) (64+4*W13.Rounds.duration)+9<=points.
Proof.
 pose proof (advanced 5 _ (Nat.le_refl _)). rewrite time13. unfold points. lia.
Qed.
Lemma large :
 4*Nat.iter 6 Wiki.Scale.twice (2*Jwiki+1)+9<=points.
Proof. pose proof (floor_many 5). unfold points. lia. Qed.
Lemma between : W13.Rounds.duration<points /\ duration<W14.Rounds.credit.
Proof.
 split;[unfold points|rewrite score14].
 - rewrite time13. pose proof (takes_all 5). lia.
 - pose proof cheap. pose proof (takes_all 6). pose proof (level_grows 7).
   pose proof (level_grows 8). pose proof (level_grows 9). lia.
Qed.
Print Assumptions cheap.
Print Assumptions from_helix.
Print Assumptions from_13.
Print Assumptions large.
Print Assumptions between.
