From Twelve Require Export Compare.
From Higher Require Import Core.

(* A call uses at most the increase in the potential 128*2^(rank+output).
   Carry the unused 128*2^rank through the sum over the subcalls. *)
Lemma price1 : bill (budget 0) add2 pt1.
Proof.
  intros n. unfold budget,add2,pt1.
  rewrite Nat.pow_add_r. change (2^0) with 1. change (2^2) with 4.
  pose proof (pow_small n). lia.
Qed.
Lemma price_more b i f p : b<=1 -> fast 2 f -> bill (budget i) f p ->
  bill (budget (S i)) (fun n => Nat.iter (n+2) f 0) (up (2*i+b) f p).
Proof.
  intros Hb Hf Hbill n. unfold up.
  pose proof (block_bill _ _ _ Hbill (n+2) 0).
  pose proof (iter_fast _ _ (n+2) 0 Hf).
  remember (Nat.iter (n+2) f 0) as u.
  unfold budget in *. rewrite Nat.pow_succ_r'.
  pose proof (pow_small i).
  change (2^0) with 1 in H.
  pose proof (raise_ineq i b n u (2^n) (2^u) (2^i) (spent f p (n+2) 0+2)).
  assert (4*2^n<=2^u).
  { replace (4*2^n) with (2^(2+n)) by (rewrite Nat.pow_add_r; reflexivity).
    apply Nat.pow_le_mono_r; lia. }
  pose proof (pow_small u). lia.
Qed.

Lemma family_bill b f p : b <= 1 -> fast 2 f -> bill (budget 0) f p ->
  forall i, bill (budget i) (tower f i) (costs f p b i).
Proof.
  intros Hb Hf Hprice i. induction i; [exact Hprice|].
  apply price_more; [assumption|apply tower_fast; assumption|assumption].
Qed.
Lemma odd_billed i : bill (budget i) (Odd i) (oddt i).
Proof. apply family_bill; [lia|exact odd_base_fast|exact price1]. Qed.
Lemma wrap_new d n m p : p+budget (n+d)*2^0 <= budget (n+d)*2^m ->
  20*n+40+18*d+p+4*m+budget 0*2^n <= budget 0*2^(m+n+d+2).
Proof.
  intros Hp.
  pose proof (pow_small (n+d)).
  pose proof (wrap_bill (n+d) m (p+4) ltac:(unfold budget in *; change (2^0) with 1 in Hp; lia)).
  pose proof (Nat.pow_le_mono_r 2 n (n+d) ltac:(lia) ltac:(lia)).
  replace (m+n+d) with (m+(n+d)) by lia.
  unfold budget in *. change (2^0) with 1 in *. lia.
Qed.
Lemma base_billed d : bill (budget 0) (baseD d) (baseT d).
Proof.
  intros n. unfold baseT,baseD,rt.
  pose proof (wrap_new d n _ _ (odd_billed (n+d) 0)). lia.
Qed.
Lemma even_billed d i : bill (budget i) (evenD d i) (evenT d i).
Proof. apply family_bill; [lia|apply fast_base|apply base_billed]. Qed.
Lemma jump_billed d : bill (budget 0) (jump d) (time d).
Proof.
  intros n. unfold time,jump,rt.
  pose proof (wrap_new d n _ _ (even_billed d (n+d) 0)). lia.
Qed.
Lemma total_bound d : d<=1 -> 16<=final d ->
  total d < Fin 3 (final d+2).
Proof.
  intros Hd Hf. eapply Nat.le_lt_trans; [|apply fin3; lia].
  unfold total.
  replace (38+time d 1+time d (first d)+(4*final d+13+2*d))
    with (time d 1+time d (first d)+(38+(4*final d+13+2*d))) by lia.
  apply (close_bill 0); [lia| |lia].
  pose proof (jump_billed d 1).
  pose proof (jump_billed d (first d)).
  fold (first d) in H. fold (final d) in H0. lia.
Qed.

(* A shift of four is enough for both launch directions. *)
Definition shift4 (f g:nat->nat) := forall x y, x+4<=y -> f x+4<=g y.
Lemma first_base d : d<=1 -> shift4 (baseD d) Fw.
Proof.
  intros Hd x y Hxy.
  assert (Ha:baseD d x + 2 <= Fw (x+d+2)).
  { unfold baseD. replace (Odd (x+d) 0+x+d+2) with (baseE (x+d)) by (unfold baseE; lia).
    apply even0_upper. }
  set (n:=x+d+2) in *.
  assert (Hn:1<=n) by (unfold n; lia).
  assert (Hny:S n<=y) by (unfold n; lia).
  eapply Nat.le_trans; [|exact (rise_rank S (S n) y y succ_fast Hny)].
  eapply Nat.le_trans with (m:=Fin n (Fin n y)).
  - change (baseD d x+2<=Fin n n) in Ha.
    pose proof (rise_mono S succ_fast succ_mono n n y ltac:(lia)).
    pose proof (fin_big n (Fin n y) Hn). unfold Fin in *. lia.
  - exact (iter_rank _ 1 2 (y+1) y (rise_fast S n succ_fast) ltac:(lia)).
Qed.
Lemma shift_iter f g : shift4 f g -> forall k, shift4 (Nat.iter k f) (Nat.iter k g).
Proof.
  intros E k x y Hxy. induction k; [exact Hxy|]. apply E. assumption.
Qed.
Lemma shift_even d : d<=1 -> forall i, shift4 (evenD d i) (FwN i).
Proof.
  intros Hd i. induction i as [|i IH]; [apply first_base; assumption|].
  intros x y Hxy.
  eapply Nat.le_trans; [exact (shift_iter _ _ IH (x+2) 0 y ltac:(lia))|].
  exact (iter_rank _ 1 (x+2) (y+1) y (rise_fast _ i Fw_fast) ltac:(lia)).
Qed.

Lemma four_calls d i b : d<=1 -> 4<=b -> S i<=b ->
  Fin 3 (evenD d (S i) 0+S i+4) <= FwN (S i) b.
Proof.
  intros Hd Hb Hi.
  assert (hu:evenD d (S i) 0+4 <= Nat.iter 2 (FwN i) b)
    by (apply (shift_iter _ _ (shift_even d Hd i) 2 0 b); lia).
  assert (hj:b <= Nat.iter 2 (FwN i) b)
    by (pose proof (iter_fast _ _ 2 b (rise_fast _ i Fw_fast)); unfold FwN; lia).
  eapply Nat.le_trans with (m:=Nat.iter 4 (FwN i) b).
  - change (Fin 3 (evenD d (S i) 0+S i+4) <= FwN i (FwN i (Nat.iter 2 (FwN i) b))).
    eapply Nat.le_trans; [apply Fin3_FwN; lia|].
    apply (rise_mono _ Fw_fast Fw_mono).
    pose proof (FwN_big i (Nat.iter 2 (FwN i) b)). unfold FwN in *. lia.
  - exact (iter_rank _ 1 4 (b+1) b (rise_fast _ i Fw_fast) ltac:(lia)).
Qed.

Definition boundary d := first d + d.
Lemma b_min d : d<=1 -> 64<boundary d.
Proof.
  intros Hd. unfold boundary.
  assert (B: 64<2*Fin 3 7) by (apply small_to_big,first64; lia).
  destruct d as [|[|d]]; [| |lia].
  - eapply Nat.lt_le_trans; [exact B|].
    exact (Nat.le_trans _ _ _ (uniform_first false) (Nat.le_add_r _ _)).
  - eapply Nat.lt_le_trans; [exact B|].
    exact (Nat.le_trans _ _ _ (uniform_first true) (Nat.le_add_r _ _)).
Qed.
Lemma final_eq d : final d = evenD d (boundary d) 0+boundary d+2.
Proof. unfold final,jump,boundary. lia. Qed.
Theorem adjacent d : d<=1 ->
  4*Fww (boundary d-1) < result d /\
  result d < total d /\ total d < Fww (boundary d).
Proof.
  intros Hd. pose proof (b_min d Hd) as large.
  split.
  - pose proof (second d (boundary d-1) ltac:(unfold boundary in *; lia)).
    unfold result. lia.
  - split; [apply size|].
    eapply Nat.lt_le_trans; [apply total_bound; [exact Hd|rewrite final_eq; lia]|].
    rewrite final_eq. remember (boundary d) as b. destruct b as [|b]; [lia|].
    rewrite <- Nat.add_assoc. exact (four_calls d b (S b) Hd ltac:(lia) (Nat.le_refl _)).
Qed.
Print Assumptions total_bound.
Print Assumptions adjacent.
