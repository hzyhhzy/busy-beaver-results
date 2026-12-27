From Cord Require Export Cost.
From Coil Require Import Tables Growth Parity.

(* Compare the n+1-fold recurrence with the n+2-fold recurrence. *)
Lemma chain_le f g : (forall n,f n<=g n) -> Levels.fast 2 g -> mono g ->
 forall i n,Braid.Return.chain f i n<=tower g i n.
Proof.
 intros h a b i. induction i as [|i IH];intro n;[exact (h n)|].
 change (Nat.iter (S n) (Braid.Return.chain f i) 0<=Nat.iter (n+2) (tower g i) 0).
 eapply Nat.le_trans;[exact (below_it _ _ IH (powered_mono _ a b i) (S n) 0 0 (Nat.le_refl _))|].
 exact (iter_rank _ 2 (S n) (n+2) 0 (tower_fast _ _ a) ltac:(lia)).
Qed.
Lemma down_le f g h : (forall n,f n<=g n) -> Levels.fast 2 g -> mono g -> mono h ->
 forall i n,Braid.Return.down f h i n<=Loom.Steps.down g h i n.
Proof.
 intros e a b c i. induction i as [|i IH];intro n;[apply Nat.le_refl|].
 eapply Nat.le_trans;[exact (IH (Braid.Return.chain f (S i) n))|].
 exact (Spool.Gap.down_mono _ h a c i _ _ (chain_le _ _ e a b (S i) n)).
Qed.
Lemma base_mono : mono add2. Proof. intros x y h. unfold add2. lia. Qed.
Lemma diag_le x : Braid.Return.diag x<=diag3 x.
Proof.
 eapply Nat.le_trans;[exact (down_le add2 add2 add2 (fun n=>Nat.le_refl _)
                     odd_base_fast base_mono base_mono x 0)|].
 rewrite plus_one. eapply Nat.le_trans;[|apply Nat.le_succ_diag_r].
 exact (down_index _ _ 0 odd_base_fast base_mono x (S x) ltac:(lia)).
Qed.
Lemma turn_le n : Braid.Paths.turn n<=phase n.
Proof.
 eapply Nat.le_trans;[exact (down_le _ _ Loom.Steps.idle diag_le fast3 diagonal_mono
                  (fun x y e=>e) (n+2) 0)|].
 exact (desc_mono (n+2) (n+4) ltac:(lia)).
Qed.
Lemma factor2 n : 2*n+5<=diag3 n.
Proof. rewrite plus_one. pose proof (Loom.Growth.step_double n). lia. Qed.
Lemma d0 : diag3 0=7. Proof. reflexivity. Qed.
Local Opaque diag3 Braid.Return.diag.
Lemma seed_room : 4*Braid.Paths.seed+15<=seed.
Proof.
 rewrite start_value. change (4*Braid.Return.diag 8+15<=Nat.iter (tower diag3 2 0+2) diag3 0).
 eapply Nat.le_trans;[|exact (iter_rank _ _ 5 (tower diag3 2 0+2) 0 fast3
                       ltac:(pose proof (tower_start _ 2 fast3);lia))].
 pose proof (diag_le 8).
 pose proof (diagonal_mono 8 (diag3 (diag3 0)) ltac:(rewrite d0;pose proof (factor2 7);lia)).
 pose proof (factor2 (Nat.iter 3 diag3 0)).
 pose proof (factor2 (Nat.iter 4 diag3 0)).
 change (diag3 8<=Nat.iter 3 diag3 0) in H0.
 change (2*Nat.iter 3 diag3 0+5<=Nat.iter 4 diag3 0) in H1.
 change (2*Nat.iter 4 diag3 0+5<=Nat.iter 5 diag3 0) in H2. lia.
Qed.
Local Opaque seed Braid.Paths.seed phase Braid.Paths.turn Fww.
Lemma paired i : width i<=Nat.iter i phase seed.
Proof.
 exact (below_it _ _ turn_le phase_mono i Braid.Paths.seed seed ltac:(pose proof seed_room;lia)).
Qed.
Lemma extra i j : S i<=j -> 4*width i+2<=Nat.iter j phase seed.
Proof.
 intro h. eapply Nat.le_trans;[|exact (Coil.Growth.lift _ _ h)].
 pose proof (paired i). pose proof (fourfold (Nat.iter i phase seed)).
 change (4*width i+2<=phase (Nat.iter i phase seed)). lia.
Qed.
Local Opaque Braid.Paths.count0 count1 count2 count3.
Lemma gap1 : 4*Braid.Paths.first+2<=first.
Proof.
 rewrite Braid.Growth.batch1. apply (extra _ count1).
 pose proof seed_room. pose proof size1. pose proof (Braid.Parity.size _ seed_good). lia.
Qed.
Lemma gap2 : 4*Braid.Paths.second+2<=second.
Proof.
 rewrite Braid.Growth.batch2. apply (extra _ count2).
 pose proof gap1. pose proof size2. pose proof (Braid.Parity.size _ (batch_good Braid.Paths.seed)).
 fold Braid.Paths.first in H1. lia.
Qed.
Lemma end_pair i j : S i<=j -> 2*Fww (width i)<=Nat.iter j phase seed.
Proof.
 intro q. eapply Nat.le_trans;[|exact (Coil.Growth.lift _ _ q)].
 exact (Coil.Growth.larger (Nat.iter i phase seed) (width i) (Nat.le_trans _ _ _ (paired i) (Nat.le_add_r _ _))).
Qed.
Lemma gap3 : 2*Fww Braid.Paths.final<=final.
Proof.
 rewrite Braid.Growth.batch3.
 set (i:=Braid.Paths.count0 Braid.Paths.second).
 assert (g:S i<=count3).
 { unfold i. pose proof gap2. pose proof size3.
   pose proof (Braid.Parity.size _ (batch_good Braid.Paths.first)). fold Braid.Paths.second in H1. lia. }
 exact (end_pair _ _ g).
Qed.
Local Opaque Braid.Paths.final final Braid.Paths.duration.
Theorem order : Braid.Paths.duration<points.
Proof. pose proof gap3. pose proof Cord.Cost.upper. unfold points. lia. Qed.
Print Assumptions turn_le.
Print Assumptions seed_room.
Print Assumptions order.
