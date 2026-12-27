From Summit Require Export Results.
From Summit Require Import Net.
Lemma Gbill : bill (budget 0) extra price0.
Proof.
 intros n. unfold price0,extra.
 pose proof (Costs.even_bill n 0) as h.
 change (fee1 n 0 + budget n * 2^0 <= budget n * 2^(Even n 0)) in h.
 pose proof (Costs.wrap_bill n (Even n 0) (fee1 n 0) ltac:(lia)).
 pose proof (Nat.pow_le_mono_r 2 (Even n 0+n+2) (Even n 0+n+3) ltac:(lia) ltac:(lia)) as a.
 pose proof (Nat.mul_le_mono_l _ _ (budget 0) a). lia.
Qed.
Lemma all_charges i : bill (budget i) (tower extra i) (fee0 i).
Proof. apply all_triples;[lia|exact Height.fast0|exact Gbill]. Qed.
Local Opaque extra Fww fee0.
Lemma cost_first : fee0 8 0<=budget 8*2^first.
Proof. pose proof (all_charges 8 0). unfold first. lia. Qed.
Lemma cost_last :
 spent (tower extra 7) (fee0 7) (first+2) 0<=budget 7*2^value.
Proof.
 pose proof (block_bill _ _ _ (all_charges 7) (first+2) 0).
 change (spent (tower extra 7) (fee0 7) (first+2) 0<=budget 7*2^(Nat.iter (first+2) (tower extra 7) 0)).
 lia.
Qed.
Lemma ordered : first+2<=value.
Proof. exact (tower_fast extra 8 Height.fast0 first). Qed.
Lemma length : 14<=first.
Proof. pose proof (tower_start extra 8 Height.fast0). unfold first. lia. Qed.
Local Opaque first.
Lemma total_bill : total<=2^(value+16).
Proof.
 pose proof cost_first. pose proof cost_last.
 pose proof ordered. pose proof (Nat.pow_le_mono_r 2 first value ltac:(lia) ltac:(lia)).
 pose proof (pow_small value).
 unfold budget in *. change (2^8) with 256 in *. change (2^7) with 128 in *.
 unfold total,charge,ut3. fold value.
 replace (value+16) with (8+(8+value)) by lia.
 rewrite !Nat.pow_add_r. change (2^8) with 256. lia.
Qed.
Local Opaque value total.
Lemma time : total<=Fw value.
Proof.
 pose proof length. pose proof ordered.
 eapply Nat.le_trans;[|exact (Fin3_Fw value ltac:(lia))].
 eapply Nat.le_trans;[|exact (Nat.lt_le_incl _ _ (fin3 value ltac:(lia)))].
 eapply Nat.le_trans;[exact total_bill|].
 apply Nat.pow_le_mono_r;lia.
Qed.
Print Assumptions all_charges.
Print Assumptions total_bill.
Print Assumptions time.
