From Helix Require Export Boot.

Lemma cheap_zero : Jet.Compare.saved Flare.Return.diag v_zero Jet.Pair.v_zero 2.
Proof.
 intro n. pose proof (Jet.Compare.saved_zero n) as h.
 change (4*n+10+wait_odd n+2*Flare.Return.diag n<=Jet.Pair.v_zero n+2*n+2) in h.
 unfold v_zero. lia.
Qed.
Local Opaque v_zero.
Lemma shift i n d e :
 tails diag v_zero (fun x=>4*x+d) i n+e =
 tails diag v_zero (fun x=>4*x+e) i n+d.
Proof. revert n. induction i;intro n;cbn [tails];[lia|pose proof (IHi (value diag i n));lia]. Qed.
Lemma price_compare k d e :
 tails diag v_zero (fun x=>4*x+d) k 0 + 2*W13.Rounds.descend k+e<=
 Jet.Return.tails Jet.Return.diag Jet.Pair.v_zero (fun x=>4*x+e) k 0 +2+d.
Proof.
 pose proof (Jet.Compare.every_r _ _ _ _ _ _ cheap_zero (Jet.Compare.saved_last (fun x=>4*x+e)) k 0) as h.
 change (tails diag v_zero (fun x=>4*x+e) k 0+2*W13.Rounds.descend k <=
  Jet.Return.tails Jet.Return.diag Jet.Pair.v_zero (fun x=>4*x+e) k 0+2*0+(0+Jet.Compare.slack k)) in h.
 pose proof (shift k 0 d e). destruct k;cbn [Jet.Compare.slack] in *;lia.
Qed.
Lemma regular i d :
 fee i d + 2*level i +11<= W13.Rounds.first_fee (index i)+2+d.
Proof. exact (price_compare (index i) d 11). Qed.
Lemma last_price i :
 fee i 71 +2*level i+9<= W13.Rounds.last_fee (index i)+2+71.
Proof. exact (price_compare (index i) 71 9). Qed.
Local Opaque level fee W13.Rounds.first_fee W13.Rounds.last_fee.
Lemma before_step k : before (S k)=before k+W13.Rounds.first_fee (index k).
Proof.
 unfold before. rewrite <-Nat.add_assoc.
 reflexivity.
Qed.
Lemma start_fee : before 0=75.
Proof. reflexivity. Qed.
Local Opaque index before.
Lemma cheap : duration<finish_time 4.
Proof.
 unfold duration,finish_time. pose proof (before_step 3). pose proof (before_step 2). pose proof (before_step 1). pose proof (before_step 0). pose proof start_fee.
 pose proof (regular 0 33). pose proof (regular 1 127).
 pose proof (regular 2 87). pose proof (regular 3 33).
 pose proof (last_price 4). pose proof (levels_large 4). pose proof (levels_large 3). lia.
Qed.
Local Opaque Jet.Pair.duration W13.Rounds.credit duration finish_time.
Lemma between : Jet.Pair.duration<points /\ duration<W13.Rounds.credit.
Proof.
 split;[unfold points|rewrite score13].
 - pose proof twelve_time. pose proof (takes_all 1). pose proof (level_grows 2).
   pose proof (level_grows 3). lia.
 - pose proof cheap. pose proof (takes_all 4). lia.
Qed.
Lemma from_jet :
 4*Nat.iter 2 Wiki.Scale.twice Jet.Pair.duration+11<=points.
Proof.
 assert (h:Jet.Pair.duration+1<=level 2).
 { pose proof twelve_time. pose proof (takes_all 1). lia. }
 pose proof (many2 _ _ h 1).
 change (2*Nat.iter 2 Wiki.Scale.twice Jet.Pair.duration+2<=level 4) in H.
 unfold points. lia.
Qed.
Lemma large :
 4*Nat.iter 4 Wiki.Scale.twice (2*Jwiki+1)+11<=points.
Proof. pose proof (floor_many 3). unfold points. lia. Qed.
Print Assumptions cheap.
Print Assumptions between.
Print Assumptions from_jet.
Print Assumptions large.
