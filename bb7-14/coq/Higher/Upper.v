From Higher Require Import Core Stride.

(* Monotonicity inside each finite chain and at its diagonal. *)
Definition mono (f:nat->nat) := forall x y, x <= y -> f x <= f y.
Lemma iter_mono f : mono f -> forall k, mono (Nat.iter k f).
Proof.
  intros Hf k. induction k; intros x y Hxy; [assumption|apply Hf; apply IHk; exact Hxy].
Qed.
Lemma rise_mono g : fast 1 g -> mono g -> forall i, mono (rise g i).
Proof.
  intros Hg Hm i. induction i; [assumption|].
  intros x y Hxy. cbn [rise]. eapply Nat.le_trans.
  - exact (iter_mono _ IHi (x+1) _ _ Hxy).
  - apply (iter_rank _ 1); [apply rise_fast; assumption|lia].
Qed.
Definition diag (g:nat->nat) x := rise g x x.
Lemma diag_mono g : fast 1 g -> mono g -> mono (diag g).
Proof.
  intros Hg Hm x y Hxy. eapply Nat.le_trans.
  - exact (rise_mono _ Hg Hm x _ _ Hxy).
  - exact (rise_rank _ _ _ _ Hg Hxy).
Qed.
Lemma succ_mono : mono S. Proof. intros x y Hxy; lia. Qed.
Lemma Fw_mono : mono Fw.
Proof. exact (diag_mono _ succ_fast succ_mono). Qed.
Lemma Fww_mono : mono Fww.
Proof. exact (diag_mono _ Fw_fast Fw_mono). Qed.
Lemma succ_it k x : Nat.iter k S x = k+x.
Proof.
  induction k; [reflexivity|]. change (S (Nat.iter k S x) = S (k+x)). congruence.
Qed.
Lemma fin1 x : Fin 1 x = 2*x+1.
Proof. change (Nat.iter (x+1) S x = 2*x+1). rewrite succ_it. lia. Qed.
Lemma fin_big i x : 1 <= i -> 2*x+1 <= Fin i x.
Proof. intros Hi. rewrite <- fin1. exact (rise_rank _ _ _ _ succ_fast Hi). Qed.
Lemma Fw_big x : 2*x+1 <= Fw x.
Proof. destruct x; [reflexivity|apply fin_big; lia]. Qed.
Lemma FwN_big i x : 2*x+1 <= FwN i x.
Proof.
  eapply Nat.le_trans; [apply Fw_big|].
  exact (rise_rank Fw 0 i x Fw_fast ltac:(lia)).
Qed.
Lemma Fww_big x : Fw x <= Fww x.
Proof. exact (rise_rank Fw 0 x x Fw_fast ltac:(lia)). Qed.

Definition upper (f g:nat->nat) := forall n, f n+2 <= g (n+2).
Lemma iter_upper f g : upper f g -> mono g -> forall k x y,
   x+2 <= y -> Nat.iter k f x+2 <= Nat.iter k g y.
Proof.
  intros Hu Hm k x y Hxy. induction k; [assumption|].
  eapply Nat.le_trans; [apply Hu|apply Hm; exact IHk].
Qed.
Lemma tower_upper f g b : fast 1 g -> mono g -> upper f (rise g b) ->
  forall i, upper (tower f i) (rise g (i+b)).
Proof.
  intros Hg Hm Hu i. induction i; [exact Hu|].
  intros n. cbn [Nat.add tower rise].
  eapply Nat.le_trans.
  - exact (iter_upper _ _ IHi (rise_mono _ Hg Hm _) (n+2) 0 (n+2) ltac:(lia)).
  - apply (iter_rank _ 1); [apply rise_fast; assumption|lia].
Qed.
Lemma odd_upper i : upper (Odd i) (Fin (S i)).
Proof.
  replace (S i) with (i+1) by lia. apply tower_upper.
  - exact succ_fast.
  - exact succ_mono.
  - intros n. change (n+2+2 <= Fin 1 (n+2)). rewrite fin1. lia.
Qed.

(* Both diagonal activation rules pay two extra units at their input. *)
Lemma wrapped g i n y : fast 1 g -> mono g ->
  (forall z, 2*z+1 <= rise g i z) -> y+2 <= rise g i 2 ->
  y+n+2+2 <= rise g (S i) (n+2).
Proof.
  intros Hg Hm Hd Hy.
  pose proof (rise_mono _ Hg Hm i 2 (n+2) ltac:(lia)).
  pose proof (Hd (n+2)).
  pose proof (Hd (rise g i (n+2))).
  eapply Nat.le_trans with (m:=Nat.iter 2 (rise g i) (n+2)).
  - change (y+n+2+2 <= rise g i (rise g i (n+2))). lia.
  - cbn [rise]. apply (iter_rank _ 1); [apply rise_fast; assumption|lia].
Qed.
Lemma even0_upper : upper baseE Fw.
Proof.
  intros n. unfold baseE,Fw,Fin. replace (n+2) with (S (S n)) at 1 by lia.
  apply (wrapped S (S n) n _ succ_fast succ_mono);
    [intros; apply fin_big; lia|exact (odd_upper n 0)].
Qed.
Lemma even_upper i : upper (Even i) (FwN i).
Proof.
  pose proof (tower_upper _ _ 0 Fw_fast Fw_mono even0_upper i) as Hu.
  now rewrite Nat.add_0_r in Hu.
Qed.
Lemma Gupper : upper Gfun Fww.
Proof.
  intros n. unfold Gfun. eapply Nat.le_trans.
  - apply (wrapped Fw n n _ Fw_fast Fw_mono);
      [intros; apply FwN_big|exact (even_upper n 0)].
  - exact (rise_rank Fw (S n) (n+2) (n+2) Fw_fast ltac:(lia)).
Qed.

(* There is ample room for the physical runtime in one more application
   of Fin 3. The next section bounds the runtime by a single exponential. *)
Lemma pow_small n : n+1 <= 2^n.
Proof. pose proof (Nat.pow_gt_lin_r 2 n ltac:(lia)); lia. Qed.
Lemma pow_large n : 3 <= n -> 2*n+10 <= 2^(n+1).
Proof.
  intros Hn. induction Hn; [cbn; lia|].
  replace (S m+1) with (S (m+1)) by lia. rewrite Nat.pow_succ_r'. lia.
Qed.
Lemma double_iter k x : 1 <= x -> 2^k <= Nat.iter k (Fin 1) x.
Proof.
  intros Hx. induction k; [assumption|].
  change (2^S k <= Fin 1 (Nat.iter k (Fin 1) x)).
  rewrite fin1, Nat.pow_succ_r'. lia.
Qed.
Lemma fin2 x : 1 <= x -> 2^(x+1) <= Fin 2 x.
Proof. apply double_iter. Qed.
Lemma fin3 x : 3 <= x -> 2^(2*x+10) < Fin 3 x.
Proof.
  intros Hx. pose proof (pow_large x Hx).
  pose proof (fin2 x ltac:(lia)).
  eapply Nat.lt_le_trans with (m:=2^(Fin 2 x+1)).
  - apply Nat.pow_lt_mono_r; lia.
  - eapply Nat.le_trans; [apply fin2; lia|].
    change (Nat.iter 2 (Fin 2) x <= Nat.iter (x+1) (Fin 2) x).
    apply (iter_rank _ 1); [apply rise_fast; exact succ_fast|lia].
Qed.
Lemma one_more g i n x : fast 1 g -> mono g ->
  (forall z, 3 <= z -> Fin 3 z <= rise g i z) -> 1 <= n -> 3 <= x ->
  x <= rise g i n -> Fin 3 x <= rise g (S i) n.
Proof.
  intros Hg Hm H3 Hn Hx Hmax. eapply Nat.le_trans; [apply H3; assumption|].
  eapply Nat.le_trans; [exact (rise_mono g Hg Hm i x _ Hmax)|].
  change (Nat.iter 2 (rise g i) n <= Nat.iter (n+1) (rise g i) n).
  apply (iter_rank _ 1); [apply rise_fast; assumption|lia].
Qed.
Lemma Fin3_Fw x : 3 <= x -> Fin 3 x <= Fw x.
Proof. intros Hx. exact (rise_rank _ _ _ _ succ_fast Hx). Qed.
Lemma Fin3_FwN i x : 3 <= x -> Fin 3 x <= FwN i x.
Proof.
  intros Hx. eapply Nat.le_trans; [apply Fin3_Fw; assumption|].
  exact (rise_rank Fw 0 i x Fw_fast ltac:(lia)).
Qed.
Lemma margin_main x : Fin 3 (Even x (2*x)+2) <= Fww (2*x+2).
Proof.
  eapply Nat.le_trans with (m:=FwN (S x) (2*x+2)).
  - apply (one_more _ _ _ _ Fw_fast Fw_mono (Fin3_FwN x));
      [lia|pose proof (even_fast x (2*x)); lia|apply even_upper].
  - exact (rise_rank Fw (S x) (2*x+2) (2*x+2) Fw_fast ltac:(lia)).
Qed.
Lemma margin_iter x : Fin 3 (Nat.iter (x+1) Gfun (2*x+1)+2) <= Fww1 (2*x+3).
Proof.
  pose proof (iter_fast _ _ (x+1) (2*x+1) Gfast).
  pose proof (iter_upper _ _ Gupper Fww_mono (x+1) (2*x+1) (2*x+3) ltac:(lia)).
  eapply Nat.le_trans; [apply Fin3_Fw; lia|].
  eapply Nat.le_trans; [apply Fww_big|].
  eapply Nat.le_trans; [apply Fww_mono; exact H0|].
  change (Nat.iter (S (x+1)) Fww (2*x+3) <= Nat.iter (2*x+3+1) Fww (2*x+3)).
  apply (iter_rank _ 1); [exact Fww_fast|lia].
Qed.

(* Charge a call by the increase in an exponential potential.  In a
   block of calls all intermediate charges cancel exactly. *)
Definition budget i := 128*2^i.
Definition bill (a:nat) (f p:nat->nat) :=
  forall n, p n + a*2^n <= a*2^(f n).
Lemma block_bill a f p : bill a f p -> forall k n,
   spent f p k n + a*2^n <= a*2^(Nat.iter k f n).
Proof.
  intros Hb k n. induction k; [reflexivity|].
  change (spent f p k n + p (Nat.iter k f n) + a*2^n <= a*2^(f (Nat.iter k f n))).
  specialize (Hb (Nat.iter k f n)). lia.
Qed.
Lemma ot_bill : bill (budget 0) add2 ot.
Proof.
  intros n. unfold budget, add2, ot. rewrite Nat.pow_add_r.
  pose proof (pow_small n). change (2^0) with 1. change (2^2) with 4. lia.
Qed.
Lemma raise_ineq i b n u h e q c :
   b <= 1 -> n+2 <= u -> 4*h <= e -> u+1 <= e -> i+1 <= q ->
   c <= 128*q*e ->
   2*n+8*(2*i+b)+24+8*u+c+128*(2*q)*h <= 128*(2*q)*e.
Proof. intros. nia. Qed.
Lemma bill_up b i f p : b <= 1 -> fast 2 f -> bill (budget i) f p ->
   bill (budget (S i)) (fun n => Nat.iter (n+2) f 0) (upcost (2*i+b) f p).
Proof.
  intros Hb Hf Hprice n. unfold upcost.
  pose proof (block_bill _ _ _ Hprice (n+2) 0).
  pose proof (iter_fast _ _ (n+2) 0 Hf).
  remember (Nat.iter (n+2) f 0) as u.
  unfold budget in *. rewrite Nat.pow_succ_r'.
  apply raise_ineq; try lia; try apply pow_small.
  replace (4*2^n) with (2^(2+n)) by (rewrite Nat.pow_add_r; reflexivity).
  apply Nat.pow_le_mono_r; lia.
Qed.
Lemma all_prices b f p : b <= 1 -> fast 2 f -> bill (budget 0) f p ->
   forall i, bill (budget i) (tower f i) (prices f p b i).
Proof.
  intros Hb Hf Hprice i. induction i; [exact Hprice|].
  apply bill_up; [assumption|apply tower_fast; assumption|assumption].
Qed.
Lemma odd_bill i : bill (budget i) (Odd i) (odd_time i).
Proof. apply all_prices; [lia|exact odd_base_fast|exact ot_bill]. Qed.
Lemma wrap_ineq n m q e p :
  n+1 <= q -> m+1 <= e -> p <= 128*q*e ->
  20*n+36+p+4*m+128*q <= 128*(e*q*4).
Proof. intros. nia. Qed.
Lemma wrap_bill n m p : p <= budget n*2^m ->
   20*n+36+p+4*m+budget 0*2^n <= budget 0*2^(m+n+2).
Proof.
  unfold budget. rewrite !Nat.pow_add_r. change (2^0) with 1. change (2^2) with 4.
  rewrite Nat.mul_1_r. intros Hp. apply wrap_ineq; [apply pow_small|apply pow_small|exact Hp].
Qed.
Lemma zero_bill : bill (budget 0) baseE zerot.
Proof.
  intros n. unfold zerot,se,rt,baseE.
  pose proof (odd_bill n 0).
  pose proof (wrap_bill n (Odd n 0) (odd_time n 0) ltac:(lia)). lia.
Qed.
Lemma even_bill i : bill (budget i) (Even i) (even_time i).
Proof. apply all_prices; [lia|exact even_base_fast|exact zero_bill]. Qed.
Lemma Gbill : bill (budget 0) Gfun gt.
Proof.
  intros s. unfold gt,se,rt,Gfun.
  pose proof (even_bill s 0).
  pose proof (wrap_bill s (Even s 0) (even_time s 0) ltac:(lia)). lia.
Qed.
Lemma close_bill i m p u : i <= m -> p <= budget i*2^m -> u <= 6*m+2*i+21 ->
   p+u <= 2^(2*(m+2)+10).
Proof.
  intros Hi Hp Hu. eapply Nat.le_trans with (m:=2^(m+m+8)).
  - rewrite !Nat.pow_add_r. change (2^8) with 256. unfold budget in Hp.
    pose proof (pow_small m).
    pose proof (Nat.pow_le_mono_r 2 i m ltac:(lia) Hi). nia.
  - apply Nat.pow_le_mono_r; lia.
Qed.
Lemma main_bill x : Tmain x <= 2^(2*(Even x (2*x)+2)+10).
Proof.
  unfold Tmain. apply close_bill with (i:=x).
  - pose proof (even_fast x (2*x)). lia.
  - pose proof (even_bill x (2*x)). lia.
  - remember (Even x (2*x)) as m. destruct x; unfold postX; lia.
Qed.
Lemma iter_bill x : Titer x <= 2^(2*(Nat.iter (x+1) Gfun (2*x+1)+2)+10).
Proof.
  unfold Titer. apply close_bill with (i:=0); try lia.
  pose proof (block_bill _ _ _ Gbill (x+1) (2*x+1)). lia.
Qed.
Theorem primary_bounds x : Fww x < Tmain x /\ Tmain x < Fww (2*x+2).
Proof.
  split; [exact (proj1 (primary x))|].
  eapply Nat.le_lt_trans; [apply main_bill|].
  eapply Nat.lt_le_trans; [apply fin3; pose proof (even_fast x (2*x)); lia|apply margin_main].
Qed.
Theorem iterated_bounds x : Fww1 x < Titer x /\ Titer x < Fww1 (2*x+3).
Proof.
  split; [exact (proj1 (iterated x))|].
  eapply Nat.le_lt_trans; [apply iter_bill|].
  eapply Nat.lt_le_trans; [apply fin3; pose proof (iter_fast _ _ (x+1) (2*x+1) Gfast); lia|apply margin_iter].
Qed.
Print Assumptions primary_bounds.
Print Assumptions iterated_bounds.
