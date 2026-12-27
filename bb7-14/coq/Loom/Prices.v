From Loom Require Export Scale.

(* Use b units to cover 16 times the input and level, plus 64.
   Pay for every step, leaving at least 16 times the output. *)
Definition covers (h:nat->nat) i (f p:nat->nat) :=
  forall n b, 64+16*i+16*n<=b -> b+p n+16*f n<=h b.

Lemma repeated h i f p : covers h i f p -> forall m b,
   64+16*i<=b -> b+spent f p m 0+16*Nat.iter m f 0<=Nat.iter m h b.
Proof.
  intros small m b hb. induction m as [|m IH]; [cbn;lia|].
  change (b+(spent f p m 0+p (Nat.iter m f 0))+16*f (Nat.iter m f 0)
    <=h (Nat.iter m h b)).
  pose proof (small (Nat.iter m f 0) (Nat.iter m h b) ltac:(lia)). lia.
Qed.
Lemma v_next h i f p a : a<=1 ->
  (forall b,2*b+1<=h b) -> covers h i f p ->
  forall n b, 64+16*(S i)+16*n<=b ->
  b+upcost (2*i+a) f p n+16*Nat.iter (n+2) f 0<=Nat.iter (n+3) h b.
Proof.
  intros Ha dbl sm n b hb. unfold upcost.
  pose proof (repeated _ _ _ _ sm (n+2) b ltac:(lia)).
  replace (n+3) with (S(n+2)) by lia.
  change (b+(2*n+8*(2*i+a)+24+8*Nat.iter (n+2) f 0+spent f p (n+2) 0)
              +16*Nat.iter (n+2) f 0<=h (Nat.iter (n+2) h b)).
  pose proof (dbl (Nat.iter (n+2) h b)). lia.
Qed.
Lemma r_next h i f p a g e : a<=1 ->
  (forall b,2*b+1<=h b) -> covers h i f p -> covers h i g e ->
  forall n b, 64+16*(S i)+16*n<=b ->
  b+(2*n+8*(2*i+a)+10+spent f p (n+2) 0+e (Nat.iter (n+2) f 0))
                 +16*g (Nat.iter (n+2) f 0)<=Nat.iter (n+4) h b.
Proof.
  intros Ha dbl sm tail n b hb.
  pose proof (repeated _ _ _ _ sm (n+2) b ltac:(lia)).
  replace (n+4) with (S(S(n+2))) by lia.
  remember (Nat.iter (n+2) f 0) as u.
  change (b+(2*n+8*(2*i+a)+10+spent f p (n+2) 0+e u)+16*g u
         <= h (h (Nat.iter (n+2) h b))).
  pose proof (tail u (Nat.iter (n+2) h b) ltac:(lia)).
  pose proof (dbl (h (Nat.iter (n+2) h b))). lia.
Qed.

Lemma families a f p g e h r : a<=1 -> fast 1 h ->
   (forall i b, 2*b+1<=rise h (i+r) b) ->
   covers (rise h r) 0 f p -> covers (rise h r) 0 g e ->
   forall i, covers (rise h (i+r)) i (tower f i) (prices f p a i) /\
             covers (rise h (i+r)) i (down f g i) (tails a f p e i).
Proof.
  intros Ha incH dbl startv startr i.
  induction i as [|i [hv hr]];[split;assumption|].
  split; intros n b hb.
  - eapply Nat.le_trans;[exact (v_next _ i _ _ a Ha (dbl i) hv n b hb)|].
    exact (iter_rank _ 1 (n+3) (b+1) b (rise_fast _ (i+r) incH) ltac:(lia)).
  - eapply Nat.le_trans;[exact (r_next _ i _ _ a _ _ Ha (dbl i) hv hr n b hb)|].
    exact (iter_rank _ 1 (n+4) (b+1) b (rise_fast _ (i+r) incH) ltac:(lia)).
Qed.

Lemma odd_cost i :
   covers (Fin (i+3)) i (down add2 add2 i) (tails 1 add2 ot r_one i).
Proof.
  assert (b: covers (Fin 3) 0 add2 ot).
  { intros n x hx. eapply Nat.le_trans;[|apply quick;lia]. unfold ot,add2. nia. }
  assert (c: covers (Fin 3) 0 add2 r_one).
  { intros n x hx. eapply Nat.le_trans; [|apply quick;lia]. unfold r_one,add2. nia. }
  exact (proj2 (families 1 add2 ot add2 r_one S 3 ltac:(lia) succ_fast
                (fun j x=>fin_big (j+3) x ltac:(lia)) b c i)).
Qed.

Lemma zero_cost : covers Fw 0 Steps.diag fee0.
Proof.
  intros n b hb.
  assert (h: 2*b+1 <= Fin (S n+3) b) by (apply fin_big;lia).
  pose proof (odd_cost (S n) 0 (Fin (S n+3) b) ltac:(lia)) as lo.
  eapply Nat.le_trans; [|exact (rise_rank S (S (S n+3)) b b succ_fast ltac:(lia))].
  eapply Nat.le_trans; [|exact (iter_rank _ 1 2 (b+1) b
                   (rise_fast _ (S n+3) succ_fast) ltac:(lia))].
  change (b+fee0 n+16*Steps.diag n<=Fin (S n+3) (Fin (S n+3) b)).
  unfold fee0,Steps.diag.
  pose proof (quick b ltac:(lia)).
  pose proof (rise_rank S 3 (S n+3) b succ_fast ltac:(lia)).
  unfold Fin in *. nia.
Qed.
Print Assumptions zero_cost.

Lemma none_cost : covers Fw 0 idle (fun _=>0).
Proof.
 intros n b hb. pose proof (Fw_big b). unfold idle;lia.
Qed.
Lemma core_cost i : covers (FwN i) i (down Steps.diag idle i)
                                 (tails 0 Steps.diag fee0 (fun _=>0) i).
Proof.
 pose proof (proj2 (families 0 Steps.diag fee0 idle (fun _=>0) Fw 0
    ltac:(lia) Fw_fast (fun j=>FwN_big (j+0)) zero_cost none_cost i)).
 rewrite Nat.add_0_r in H. exact H.
Qed.
Local Opaque Fw Fww Steps.diag fee0.
Lemma twice_big x : 2*x+1<=Fww x.
Proof. exact (FwN_big _ _). Qed.
Lemma climb i b : 64+16*i<=b ->
 b+inner_time i+16*descent i<=Fww b.
Proof.
 intro hb.
 eapply Nat.le_trans;[|exact (rise_rank _ i b b Fw_fast ltac:(lia))].
 exact (core_cost i 0 b ltac:(lia)).
Qed.
Lemma charge n b : 512+32*n<=b ->
 b+pay n+32*turn n<=Fww (Fww b).
Proof.
 intro h. pose proof (climb (n+3) b ltac:(lia)).
 pose proof (twice_big (Fww b)). unfold pay, turn. lia.
Qed.
Local Opaque pay turn.
Lemma loop_bound d n b : d+512+32*n<=b -> forall k,
 d+512+spent turn pay k n+32*Nat.iter k turn n <= Nat.iter (2*k) Fww b.
Proof.
 intros h k. induction k.
 - change (d+512+0+32*n<=b). lia.
 - pose proof (charge (Nat.iter k turn n) (Nat.iter (2*k) Fww b) ltac:(lia)).
   replace (2*S k) with (S(S(2*k))) by lia.
   change (d+512+(spent turn pay k n+pay (Nat.iter k turn n))
               +32*turn (Nat.iter k turn n)<=Fww (Fww (Nat.iter (2*k) Fww b))).
   lia.
Qed.

Lemma core_first : seed14 + inner_time 1 +16*seed13<=Fww seed14.
Proof.
 pose proof ratio.
 exact (climb 1 seed14 ltac:(lia)).
Qed.
Definition entry13 := 29 + inner_time 1 + (6*seed13+43)+inner_time 1+15.
Local Opaque seed13 seed14 turns13 turns14 inner_time.
Lemma loaded : entry13+512+32*seed13<=Fww (Fww seed14).
Proof.
 pose proof ratio. pose proof first_bound. pose proof enough.
 pose proof core_first. pose proof (twice_big (Fww seed14)). unfold entry13. lia.
Qed.
Lemma limit13 : time13<=Nat.iter (2*turns13+2) Fww seed14.
Proof.
 pose proof (loop_bound _ _ _ loaded turns13).
 rewrite iter_cat.
 change (time13<=Nat.iter (2*turns13) Fww (Fww (Fww seed14))).
 unfold time13,fees. unfold entry13 in H. lia.
Qed.
Local Opaque time13.
Lemma remove_first k : turns14=S k -> value14=Nat.iter k turn seed14.
Proof. intro e. unfold value14. rewrite e. exact (from_seed14 k). Qed.
Local Opaque value14.
Lemma gap14 :
 4*Nat.iter (2*seed13+1) twice time13+7<=score14.
Proof.
 pose proof much_more.
 assert (e:exists k,turns14=S k) by (destruct turns14;[lia|eauto]).
 destruct e as [k e].
 assert (d:2*Nat.iter (2*seed13+1) twice time13<=value14).
 { rewrite (remove_first k e).
   eapply Nat.le_trans.
   - apply Nat.mul_le_mono_l.
     exact (below_it _ _ (fun n=>below_twice n n (Nat.le_refl n)) Fww_mono (2*seed13+1) _ _ limit13).
   - rewrite <- iter_cat.
     replace (2*seed13+1+(2*turns13+2)) with (S(2*seed13+2*turns13+2)) by lia.
     apply full;lia. }
 unfold score14. lia.
Qed.
Lemma longer14 : time13<score14.
Proof.
 pose proof much_more.
 assert (e:exists k,turns14=S k) by (destruct turns14;[lia|eauto]).
 destruct e as [k e]. unfold score14. rewrite (remove_first k e).
 pose proof (rise_t (2*turns13+2) k seed14 seed14 (Nat.le_refl _) ltac:(lia)).
 pose proof limit13. lia.
Qed.
Print Assumptions limit13.
Print Assumptions gap14.
Print Assumptions longer14.
