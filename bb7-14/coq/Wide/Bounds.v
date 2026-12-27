From Higher Require Import Core Upper.
From Higher Require Firm.
From Flare Require Import Results.
From Jet Require Compare.
From W13 Require Import Rounds.

(* A budget indexed by the running level plus the value.
   The difference of two budgets pays for a whole sequence of 00 calls. *)
Definition budget (n:nat) := FwN 1 (2*n+32).
Lemma bud_mono : mono budget.
Proof. intros x y h. unfold budget. apply (rise_mono _ Fw_fast Fw_mono 1). lia. Qed.
Lemma bud_grow x : 4*budget x+3 <= budget (S x).
Proof.
 set (u:=2*x+32).
 assert (h:2*S x+32=S(S u)) by (unfold u;lia).
 unfold budget. rewrite h. fold u.
 assert (e:FwN 1 (S(S u)) = Fw (Fw (Nat.iter (u+1) Fw (S(S u))))) by reflexivity.
 rewrite e.
 pose proof (iter_mono _ Fw_mono (u+1) u (S(S u)) ltac:(lia)).
 pose proof (Fw_big (Nat.iter (u+1) Fw (S(S u)))).
 pose proof (Fw_big (Fw (Nat.iter (u+1) Fw (S(S u))))).
 change (4*Nat.iter (u+1) Fw u+3<=Fw (Fw (Nat.iter (u+1) Fw (S(S u))))). lia.
Qed.
Local Opaque Fw FwN Fww budget.
Lemma bud_large x : 16*x+48<=budget x.
Proof.
 induction x as [|x IH].
 - change (48<=FwN 1 32). pose proof (FwN_big 1 32). lia.
 - pose proof (bud_grow x). lia.
Qed.
Lemma budget_add k x y : x<=y -> budget (k+x)<=budget (k+y).
Proof. intros. apply bud_mono;lia. Qed.
Lemma before_budget x j : j<x -> 4*budget j+3<=budget x.
Proof. intros H. eapply Nat.le_trans;[exact (bud_grow _)|]. apply bud_mono. lia. Qed.

Definition cheap (a i:nat) (f c:nat->nat) := forall n,
 c n + budget (i+a*n) <= budget (i+a*f n).
Lemma cheap_iter a i f c : cheap a i f c -> forall k n,
 spent f c k n + budget (i+a*n)<=budget (i+a*Nat.iter k f n).
Proof.
  intros h k. induction k as [|k IH];intro n;[apply Nat.le_refl|].
  specialize (IH n). specialize (h (Nat.iter k f n)).
  change (spent f c k n + c (Nat.iter k f n) + budget (i+a*n)
          <=budget (i+a*f (Nat.iter k f n))). lia.
Qed.
Lemma fast_value f i n : fast 2 f -> n+2<=value f i n.
Proof. intro h. exact (Firm.lfast _ h (S i) n). Qed.
Lemma factor a : 1<=a -> forall x y,x<=y -> x<=a*y.
Proof. intros. nia. Qed.
Lemma cheap_calls a f c : 1<=a -> fast 2 f -> cheap a 0 f c ->
 forall i, cheap a i (chain f i) (costs f c i).
Proof.
 intros Ha Hf Hc i. induction i as [|i IH];[exact Hc|]. intro n.
 pose proof (cheap_iter _ _ _ _ IH (S n) 0) as s.
 set (v:=value f i n).
 change (spent (chain f i) (costs f c i) (S n) 0+budget (i+a*0)<=budget (i+a*v)) in s.
 assert (h:n+2<=v) by exact (fast_value f i n Hf).
 assert (g:S i+a*n<=i+a*v) by nia.
 pose proof (bud_mono _ _ g).
 pose proof (bud_grow (i+a*v)).
 pose proof (bud_large (i+a*v)).
 pose proof (factor a Ha v v (Nat.le_refl _)).
 change (2*n+6+spent (chain f i) (costs f c i) (S n) 0 + 8*v+8
           +budget (S i+a*n)<=budget (S i+a*v)).
 rewrite (Nat.add_succ_l i (a*v)). lia.
Qed.

Lemma down_ge f g : fast 2 f -> (forall n,n<=g n) ->
 forall i n,n<=down f g i n.
Proof.
 intros Hf Hg i. induction i as [|i IH];[exact Hg|]. intro n.
 pose proof (fast_value f i n Hf).
 change (n<=down f g i (value f i n)). specialize (IH (value f i n)). lia.
Qed.
Lemma cheap_tail a f c g e :
 1<=a -> fast 2 f -> cheap a 0 f c -> (forall n,n<=g n) ->
 (forall n,e n<=budget (a*g n)) ->
 forall i n, tails f c e i n <= budget (i+a*down f g i n).
Proof.
 intros Ha Hf Hc Hg He i. induction i as [|i IH];[exact He|]. intro n.
 pose proof (cheap_iter _ _ _ _ (cheap_calls a f c Ha Hf Hc i) (S n) 0) as s.
 set (v:=value f i n).
 change (spent (chain f i) (costs f c i) (S n) 0+budget (i+a*0)<=budget (i+a*v)) in s.
 pose proof (down_ge _ _ Hf Hg i v).
 assert (h:n+2<=v) by exact (fast_value f i n Hf).
 specialize (IH v). set (y:=down f g i v) in *.
 pose proof (budget_add i (a*v) (a*y) (Nat.mul_le_mono_l v y a ltac:(assumption))).
 pose proof (bud_grow (i+a*y)).
 pose proof (bud_large (i+a*y)).
 pose proof (factor a Ha v y ltac:(assumption)).
 change (2*n+6+spent (chain f i) (costs f c i) (S n) 0 + tails f c e i v
         <=budget (S i+a*y)).
 rewrite (Nat.add_succ_l i (a*y)). lia.
Qed.
Print Assumptions cheap_calls.
Print Assumptions cheap_tail.
