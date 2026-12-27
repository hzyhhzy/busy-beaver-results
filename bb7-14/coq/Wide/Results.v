From Higher Require Import Core Upper.
From Flare Require Import Results.
From Jet Require Compare.
From Wiki Require Scale.
From Wide Require Import Bounds Gap.
From W13 Require Rounds.
From W14 Require Rounds.

Lemma out13 k : W13.Rounds.result k 3 = level k.
Proof. reflexivity. Qed.
Lemma out14 k : W14.Rounds.result k 3 = level k.
Proof. reflexivity. Qed.
Lemma fee13 k : 75 + W13.Rounds.fee k 3 = finish_time k.
Proof.
 unfold W13.Rounds.fee, finish_time,before,index,turn.
 rewrite Nat.add_assoc. reflexivity.
Qed.
Lemma first_equiv : W13.Rounds.first_fee = Jet.Pair.first_fee.
Proof. reflexivity. Qed.
Lemma last_equiv : W13.Rounds.last_fee = Jet.Pair.last_fee.
Proof. reflexivity. Qed.
Lemma start12 : before 1 = 75 + W13.Rounds.first_fee 3.
Proof. unfold before,Wide.Core.spent. cbn [Higher.Core.spent]. reflexivity. Qed.
Lemma twelve_time : Jet.Pair.duration+10 = finish_time 1.
Proof.
 unfold finish_time,Jet.Pair.duration. rewrite start12,at_next,initial_num.
 rewrite first_equiv,last_equiv,Jet.Compare.same_middle.
 generalize (Jet.Pair.first_fee 3) (Jet.Pair.last_fee (S middle)). intros. lia.
Qed.
Lemma time13 : W13.Rounds.duration=finish_time 5.
Proof. exact (fee13 5). Qed.
Lemma score13 : W13.Rounds.credit=2*level 5+5.
Proof. unfold W13.Rounds.credit;rewrite out13;reflexivity. Qed.
Lemma score14 : W14.Rounds.credit=2*level 10+5.
Proof. unfold W14.Rounds.credit;rewrite out14;reflexivity. Qed.
Print Assumptions time13.
Print Assumptions score14.

Local Opaque level finish_time middle Jnew Jwiki Fww Scale.twice.
Lemma many k x : x+1<=level k -> forall i,
    Nat.iter i Scale.twice x + 1<=level (i+k).
Proof.
 intro H. induction i; [exact H|].
 pose proof (Scale.below_twice (Nat.iter i Scale.twice x) (level (i+k)-1) ltac:(lia)).
 pose proof (following (i+k)).
 change (Scale.twice (Nat.iter i Scale.twice x)+1<=level (S(i+k))). lia.
Qed.
Lemma many2 k x : x+1<=level k -> forall i,
    2*Nat.iter (S i) Scale.twice x + 2<=level (S(i+k)).
Proof.
 intros H i. pose proof (many _ _ H i).
 pose proof (Scale.below_twice (Nat.iter i Scale.twice x) (level (i+k)-1) ltac:(lia)).
 pose proof (following (i+k)).
 change (2*Scale.twice (Nat.iter i Scale.twice x)+2<=level (S(i+k))). lia.
Qed.
Lemma floor_many i : 2*Nat.iter (S i) Scale.twice (2*Jwiki+1)+2<=level (S i).
Proof.
 assert (e:2*Jwiki+1+1<=level 0).
 { rewrite initial_num. pose proof mid_bound. pose proof wiki_lower. lia. }
 pose proof (many2 _ _ e i). rewrite Nat.add_0_r in H. exact H.
Qed.
Local Opaque Jet.Pair.duration W13.Rounds.duration W13.Rounds.credit
             W14.Rounds.duration W14.Rounds.credit.
Lemma from12 :
 4*Nat.iter 3 Scale.twice Jet.Pair.duration+9<=W13.Rounds.credit.
Proof.
 assert (h:Jet.Pair.duration+1<=level 2).
 { pose proof twelve_time. pose proof (takes_all 1). lia. }
 pose proof (many2 _ _ h 2). rewrite score13.
 change (2*Nat.iter 3 Scale.twice Jet.Pair.duration+2<=level 5) in H. lia.
Qed.
Lemma from13 :
 4*Nat.iter 4 Scale.twice W13.Rounds.duration+9<=W14.Rounds.credit.
Proof.
 assert (h:W13.Rounds.duration+1<=level 6).
 { rewrite time13. pose proof (takes_all 5). lia. }
 pose proof (many2 _ _ h 3). rewrite score14.
 change (2*Nat.iter 4 Scale.twice W13.Rounds.duration+2<=level 10) in H. lia.
Qed.
Lemma order13 : Jet.Pair.duration < W13.Rounds.credit.
Proof.
 pose proof twelve_time. pose proof (takes_all 1).
 pose proof (level_grows 2). pose proof (level_grows 3). pose proof (level_grows 4).
 rewrite score13. lia.
Qed.
Lemma order14 : W13.Rounds.duration < W14.Rounds.credit.
Proof.
 pose proof (takes_all 5). pose proof (level_grows 6). pose proof (level_grows 7).
 pose proof (level_grows 8). pose proof (level_grows 9).
 rewrite score14,time13. lia.
Qed.
Print Assumptions from12.
Print Assumptions from13.

From Beyond Require Results.
Local Opaque Flare.Pair.credit Flare.Pair.duration.
Lemma lower_old : Fww 64<Flare.Pair.credit.
Proof.
 pose proof total_floor. pose proof roomy.
 pose proof (Fww_mono 64 (2*Jnew+1) ltac:(lia)). lia.
Qed.
Lemma jet_longer : Flare.Pair.credit < Jet.Pair.duration.
Proof. pose proof Flare.Pair.extra. pose proof Jet.Compare.pad_visible. lia. Qed.
Lemma old_times :
 exists a b c d e f,
   achieves reference a b /\ achieves Beyond.Tables.stack13 c d /\
   achieves Beyond.Tables.delay14 e f /\
   b<=a /\ d<=c /\ f<=e /\
   a<Flare.Pair.credit /\ c<Flare.Pair.credit /\ e<Flare.Pair.credit.
Proof.
 destruct Beyond.Results.beyond as [a [b [c [d [e [f
  [A [B [C [_ [_ [ha [hc [he [u [v [w _]]]]]]]]]]]]]]]]].
 exists a,b,c,d,e,f. split;[exact A|]. split;[exact B|]. split;[exact C|].
 pose proof lower_old. repeat split;lia.
Qed.

Theorem wide :
 (exists a b c d e f,
   achieves reference a b /\ achieves Beyond.Tables.stack13 c d /\
   achieves Beyond.Tables.delay14 e f /\
   b<=a /\ d<=c /\ f<=e /\
   a<Flare.Pair.credit /\ c<Flare.Pair.credit /\ e<Flare.Pair.credit) /\
 achieves Jet.Tables.flare Jet.Pair.duration Flare.Pair.credit /\
 achieves W13.Tables.standard W13.Rounds.duration W13.Rounds.credit /\
 achieves W14.Tables.standard W14.Rounds.duration W14.Rounds.credit /\
 Flare.Pair.credit < Jet.Pair.duration /\
 Jet.Pair.duration < W13.Rounds.credit /\
 W13.Rounds.credit+63 <= W13.Rounds.duration /\
 W13.Rounds.duration < W14.Rounds.credit /\
 W14.Rounds.credit+118 <= W14.Rounds.duration /\
 4*Nat.iter 3 Scale.twice Jet.Pair.duration+9<=W13.Rounds.credit /\
 4*Nat.iter 4 Scale.twice W13.Rounds.duration+9<=W14.Rounds.credit /\
 4*Nat.iter 5 Scale.twice (2*Jwiki+1)+9<=W13.Rounds.credit /\
 4*Nat.iter 10 Scale.twice (2*Jwiki+1)+9<=W14.Rounds.credit.
Proof.
 split; [exact old_times|].
 split; [exact (proj1 (proj2 Jet.Compare.longer))|].
 split; [exact W13.Rounds.blank_run|]. split; [exact W14.Rounds.blank_run|].
 split; [exact jet_longer|]. split; [exact order13|]. split; [exact W13.Rounds.beats_score|].
 split; [exact order14|]. split; [exact W14.Rounds.beats_score|].
 split; [exact from12|]. split; [exact from13|].
 split.
 - rewrite score13. pose proof (floor_many 4). lia.
 - rewrite score14. pose proof (floor_many 9). lia.
Qed.
Check wide.
Print Assumptions old_times.
Print Assumptions wide.
