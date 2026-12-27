From Horn Require Export Charges.
From Summit Require Import Net.

(* Value bounds independent of the time accounting in Charges. *)
Lemma all_towers f h r : fast 1 h ->
 (forall i x,2*x+1<=rise h (i+r) x) ->
 covers (rise h r) 0 f (fun _=>0) ->
 forall i n b,64+16*i+16*n<=b ->
 b+16*tower f i n<=rise h (i+r) b.
Proof.
 intros a e c i n b u.
 pose proof (proj1 (families 0 f (fun _=>0) f (fun _=>0) h r
                     ltac:(lia) a e c c i) n b u). lia.
Qed.
Lemma odd_base : covers (Fin 3) 0 add2 (fun _=>0).
Proof.
 intros n x h. eapply Nat.le_trans;[|apply quick;lia]. unfold add2. nia.
Qed.
Lemma low : covers Fw 0 baseE (fun _=>0).
Proof.
 intros n b h.
 pose proof (all_towers add2 S 3 succ_fast (fun i x=>fin_big (i+3) x ltac:(lia))
                  odd_base n 0 b ltac:(lia)).
 eapply Nat.le_trans;[|exact (rise_rank S (S(n+3)) b b succ_fast ltac:(lia))].
 eapply Nat.le_trans;[|exact (iter_rank _ 1 2 (b+1) b
        (rise_fast S (n+3) succ_fast) ltac:(lia))].
 change (b+0+16*baseE n<=Fin (n+3) (Fin (n+3) b)).
 pose proof (fin_big (n+3) (Fin (n+3) b) ltac:(lia)).
 unfold baseE,Odd,Fin in *. lia.
Qed.
Lemma middle : covers Fww 0 extra (fun _=>0).
Proof.
 intros n b h.
 pose proof (all_towers baseE Fw 0 Fw_fast (fun i=>FwN_big (i+0))
                  low n 0 b ltac:(lia)).
 rewrite Nat.add_0_r in H.
 eapply Nat.le_trans;[|exact (rise_rank Fw (S n) b b Fw_fast ltac:(lia))].
 eapply Nat.le_trans;[|exact (iter_rank _ 1 2 (b+1) b (rise_fast Fw n Fw_fast) ltac:(lia))].
 change (b+0+16*extra n<=FwN n (FwN n b)).
 pose proof (FwN_big n (FwN n b)).
 unfold extra,Even,FwN in *. lia.
Qed.
Local Opaque Fww Fw extra.
Lemma room i x : 2*x+1<=rise Fww i x.
Proof.
 exact (Nat.le_trans _ _ _ (twice_big x)
          (rise_rank Fww 0 i x Fww_fast (Nat.le_0_l _))).
Qed.
Lemma high i n b : 64+16*i+16*n<=b ->
 b+16*tower extra i n<=rise Fww i b.
Proof.
 intro h. pose proof (all_towers extra Fww 0 Fww_fast
         (fun i=>room (i+0)) middle i n b h). rewrite Nat.add_0_r in H. exact H.
Qed.
Lemma initial : 1024<=rise Fww 8 8.
Proof.
 eapply Nat.le_trans;[exact Weave.Bound.setup|].
 eapply Nat.le_trans;[exact (Fww_mono 7 8 ltac:(lia))|].
 exact (rise_rank Fww 0 8 8 Fww_fast ltac:(lia)).
Qed.
Local Opaque rise.
Lemma once : 192+16*first<=Nat.iter 2 (rise Fww 8) 8.
Proof.
 pose proof initial. pose proof (high 8 0 (rise Fww 8 8) ltac:(lia)) as a. fold first in a.
 change (192+16*first<=rise Fww 8 (rise Fww 8 8)). lia.
Qed.
Local Opaque first.
Lemma twice_value : value<=Nat.iter 3 (rise Fww 8) 8.
Proof.
 pose proof once. pose proof (high 8 first (Nat.iter 2 (rise Fww 8) 8) ltac:(lia)) as a.
 fold value in a.
 change (value<=rise Fww 8 (Nat.iter 2 (rise Fww 8) 8)). lia.
Qed.
Local Opaque value total.
Lemma raise_base k x : Fww x<=rise Fww k x.
Proof. exact (rise_rank Fww 0 k x Fww_fast (Nat.le_0_l _)). Qed.
Lemma total_time : total<=Nat.iter 4 (rise Fww 8) 8.
Proof.
 eapply Nat.le_trans;[exact Charges.time|].
 eapply Nat.le_trans;[exact (Fww_big value)|].
 eapply Nat.le_trans;[exact (raise_base 8 value)|].
 exact (rise_mono _ Fww_fast Fww_mono 8 _ _ twice_value).
Qed.
Local Transparent rise.
Theorem bound : total<=rise Fww 9 8.
Proof.
 eapply Nat.le_trans;[exact total_time|].
 exact (iter_rank _ 1 4 (8+1) 8 (rise_fast _ 8 Fww_fast) ltac:(lia)).
Qed.
Print Assumptions middle.
Print Assumptions high.
Print Assumptions bound.
