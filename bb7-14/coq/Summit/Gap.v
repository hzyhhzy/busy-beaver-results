From Summit Require Export Costs Height.

(* One extra cell of value at level 0 is propagated by each call
   at every higher level. Two calls at input 0 give two units. *)
Lemma height_step i x : tower extra i x+1<=tower extra i (S x).
Proof.
 destruct i as [|i].
 - change (extra x+1<=extra (S x)). unfold extra.
   pose proof (even_fast x (Even x 0)).
   change (Even x 0+2<=Even (S x) 0) in H. lia.
 - change (Nat.iter (x+2) (tower extra i) 0 +1 <= tower extra i (Nat.iter (x+2) (tower extra i) 0)).
   pose proof (tower_fast _ i Height.fast0 (Nat.iter (x+2) (tower extra i) 0)). lia.
Qed.
Lemma tower_mono i : mono (tower extra i).
Proof.
 intros a b h. induction h; [lia|pose proof (height_step i m);lia].
Qed.
Lemma bonus i x : tower Gfun i x+1<=tower extra i x.
Proof.
 revert x. induction i as [|i IH];intro x.
 - change (Gfun x+1<=extra x). unfold Gfun,extra. lia.
 - change (Nat.iter (x+2) (tower Gfun i) 0 +1<=Nat.iter (x+2) (tower extra i) 0).
   replace (x+2) with (S(x+1)) by lia.
   eapply Nat.le_trans;[exact (IH (Nat.iter (x+1) (tower Gfun i) 0))|].
   apply (tower_mono i).
   assert (le:forall n,tower Gfun i n<=tower extra i n) by (intro n;pose proof (IH n);lia).
   exact (below_it _ _ le
           (tower_mono i) (x+1) 0 0 (Nat.le_refl _)).
Qed.
Local Opaque Gfun extra Fww Fw.
Lemma two_units i : tower Gfun (S i) 0+2<=tower extra (S i) 0.
Proof.
 change (tower Gfun i (tower Gfun i 0)+2<=tower extra i (tower extra i 0)).
 pose proof (bonus i (tower Gfun i 0)).
 pose proof (height_step i (tower Gfun i 0)).
 pose proof (tower_mono i (S (tower Gfun i 0)) (tower extra i 0) ltac:(pose proof (bonus i 0);lia)). lia.
Qed.
Lemma large i x : 2*rise Fww i (x+1)<=tower extra (S i) x.
Proof.
 change (2*rise Fww i (x+1)<=Nat.iter (x+2) (tower extra i) 0).
 replace (x+2) with (S(x+1)) by lia.
 apply (Height.tier i (x+1) (Nat.iter (x+1) (tower extra i) 0)).
 pose proof (iter_fast _ _ (x+1) 0 (tower_fast _ i Height.fast0)). lia.
Qed.

Lemma unroll f i x : tower f (S i) (S x)=tower f i (tower f (S i) x).
Proof. reflexivity. Qed.
Lemma start_expand f i : tower f (S i) 0=tower f i (tower f i 0).
Proof. reflexivity. Qed.
Local Opaque tower.
Lemma one_more :
 Trawl.total<=tower extra 7 (S Trawl.first).
Proof.
 rewrite (unroll extra 6 Trawl.first).
 pose proof (bonus 7 Trawl.first) as h. fold Trawl.value in h.
 eapply Nat.le_trans;[exact Costs.time|].
 eapply Nat.le_trans;[exact (Fww_big Trawl.value)|].
 eapply Nat.le_trans;[exact (rise_rank Fww 0 5 Trawl.value Fww_fast ltac:(lia))|].
 pose proof (large 5 (tower extra 7 Trawl.first)).
 pose proof (rise_mono _ Fww_fast Fww_mono 5 Trawl.value (tower extra 7 Trawl.first+1) ltac:(lia)).
 lia.
Qed.
Lemma room : 2*rise Fww 5 Trawl.total<=Net.first.
Proof.
 unfold Net.first. rewrite (start_expand extra 7).
 eapply Nat.le_trans;[|exact (tower_mono 7 (S(S Trawl.first)) (tower extra 7 0)
        ltac:(pose proof (two_units 6) as e;fold Trawl.first in e;lia))].
 rewrite (unroll extra 6 (S Trawl.first)).
 eapply Nat.le_trans;[|exact (large 5 (tower extra 7 (S Trawl.first)))].
 apply Nat.mul_le_mono_l. apply (rise_mono _ Fww_fast Fww_mono 5).
 pose proof one_more. lia.
Qed.
Local Opaque Trawl.total Net.first Net.result rise rank twice.
Lemma second_gap : 6*rank twice 8 (rank twice 5 Trawl.total)+25<=Net.result.
Proof.
 eapply Nat.le_trans;[|exact (Height.strong _ room)].
 apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
 apply Height.below. apply Height.below. lia.
Qed.
Lemma longer : Trawl.total<Net.result.
Proof.
 pose proof (Height.strong _ room).
 pose proof (rise_fast _ 5 Fww_fast Trawl.total).
 pose proof (rise_fast _ 8 Fww_fast (rise Fww 5 Trawl.total)). lia.
Qed.
Print Assumptions two_units.
Print Assumptions room.
Print Assumptions second_gap.
Print Assumptions longer.
