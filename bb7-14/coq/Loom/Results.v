From Loom Require Blank13 Blank14.
From Loom Require Export Compare.
Local Opaque seed13 seed14 turns13 turns14 turn inner_time fees value13 value14.

Lemma margin13 : score13 + 24 <= time13.
Proof.
 pose proof (time_score
   (cat (Loom.Blank13.to_seed nil)
      (cat (Loom.Blank13.reload seed13)
      (cat (Loom.Blank13.to_seed (ones (2*seed13+4) nil)) Loom.Blank13.join13)))) as H.
 rewrite Loom.Blank13.score_of in H.
 change (2*value13+8 <= 5+(inner_time 1+((6*seed13+43)+
                     (inner_time 1+fees turns13 seed13 15)))) in H.
 unfold score13,time13. lia.
Qed.
Lemma margin14 : score14 + 76 <= time14.
Proof.
 pose proof (time_score
     (cat (Loom.Blank14.to_seed (U nil))
          (cat (Loom.Blank14.reload seed14) Loom.Blank14.join14))) as H.
 rewrite Loom.Blank14.score_of in H.
 change (2*value14+7 <= 10+(inner_time 3+((6*seed14+27)+fees turns14 0 14))) in H.
 unfold score14,time14. lia.
Qed.
Local Opaque W14.Rounds.duration time13 time14 score14.
Lemma crosses : W14.Rounds.duration < score13.
Proof. unfold score13. pose proof safe13. lia. Qed.
Local Opaque score13.
Definition prior : Prop := ltac:(let T := type of Wide.Results.wide in exact T).

Theorem loom :
 prior /\
 achieves L13.Tables.standard time13 score13 /\
 achieves L14.Tables.standard time14 score14 /\
 W14.Rounds.duration < score13 /\ score13+24<=time13 /\
 time13 < score14 /\ score14+76<=time14 /\
 4*wiki_once (2^22)+8<=score13 /\
 4*wiki_once (omega 6)+8<=score13 /\
 4*wiki_once (omega (omega 6))+7<=score14 /\
 4*Nat.iter (omega 6) twice W14.Rounds.duration+8<=score13 /\
 4*Nat.iter (omega (omega 6)) twice time13+7<=score14.
Proof.
 split;[exact Wide.Results.wide|].
 split;[exact Loom.Blank13.blank13|]. split;[exact Loom.Blank14.blank14|].
 split;[exact crosses|]. split;[exact margin13|].
 split;[exact longer14|]. split;[exact margin14|].
 split;[exact numeric13|]. split;[exact wiki13|]. split;[exact wiki14|].
 split;[exact from14|exact cross14].
Qed.
Check Wide.Results.wide.
Check loom.
Print Assumptions margin13.
Print Assumptions margin14.
Print Assumptions loom.
