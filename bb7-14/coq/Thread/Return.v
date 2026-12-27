From Higher Require Import Core.
From Higher Require Firm.
From Thread Require Export Engine.

Definition chain := Firm.ladder.
Definition value (f:nat->nat) k n := Nat.iter (S n) (chain f k) 0.
Lemma next f k n : chain f (S k) n = value f k n.
Proof. reflexivity. Qed.
Fixpoint down (f g:nat->nat) k n :=
  match k with 0 => g n | S i => down f g i (value f i n) end.
Definition spent0 f c n := 2*n+6+spent f c (S n) 0.
Fixpoint costs (f c:nat->nat) k n :=
  match k with 0 => c n
  | S i => spent0 (chain f i) (costs f c i) n + 8*value f i n+6 end.
Fixpoint tails (f c e:nat->nat) k n :=
  match k with 0 => e n
  | S i => spent0 (chain f i) (costs f c i) n + tails f c e i (value f i n) end.
Definition closed (P:nat->Prop) f := forall n, P n -> P (f n).
Lemma multiclosed P f : closed P f -> forall k n, P n -> P (Nat.iter k f n).
Proof.
  intros Hf k n Hn. induction k;[exact Hn|apply Hf;assumption].
Qed.
Lemma kept (P:nat->Prop) f : P 0 -> closed P f -> forall i, closed P (chain f i).
Proof.
  intros Hzero Hc i. induction i; [exact Hc|].
  intros n _. rewrite next. exact (multiclosed _ _ IHi (S n) 0 Hzero).
Qed.

Section Paths.
Local Notation t := body.
Local Notation P := even.
Definition vpath j f c := forall n z, P n ->
    runs t (c n) (X j n (V z)) (X j (f n) z).
Lemma repeat_path j f c : closed P f -> vpath j f c ->
  forall k n z, P n ->
    runs t (spent f c k n) (X j n (vs k z)) (X j (Nat.iter k f n) z).
Proof.
  intros keep path k. induction k;intros n z Hn;[reflexivity|].
  rewrite vs_more. exact (cat (IHk n (V z) Hn)
      (path _ z (multiclosed _ _ keep k _ Hn))).
Qed.
Variable f c:nat->nat.
Variable b:nat.
Hypothesis zero : P 0.
Hypothesis keep : closed P f.
Hypothesis basic : vpath b f c.
Lemma run_v i : vpath (2*i+b) (chain f i) (costs f c i).
Proof.
  induction i as [|i IH]; [exact basic|].
  intros n z hn. replace (2*S i+b) with (S(S(2*i+b))) by lia.
  via (more_v (2*i+b) n z hn).
  via (repeat_path _ _ _ (kept _ _ zero keep i) IH (S n) 0 _ zero).
  pose proof (kept _ _ zero keep (S i) n hn) as h.
  via (raise (2*i+b) (value f i n) (U z) h).
  last (raise _ (value f i n) _ h).
  all:cbn [costs]; unfold spent0,value;lia.
Qed.
Variables g e:nat->nat.
Variable z:Side.
Variable goal:nat->conf.
Hypothesis end0:forall n,P n -> runs t (e n) (X b n (R z)) (goal (g n)).
Lemma run_r i n : P n -> runs t (tails f c e i n)
    (X (2*i+b) n (R z)) (goal (down f g i n)).
Proof.
  revert n. induction i as [|i IH]; [exact end0|].
  intros n Hn. replace (2*S i+b) with (S(S(2*i+b))) by lia.
  via (more_r (2*i+b) n z Hn).
  via (repeat_path _ _ _ (kept _ _ zero keep i) (run_v i) (S n) 0 _ zero).
  last (IH (value f i n) (kept _ _ zero keep (S i) n ltac:(assumption))).
  all:cbn [tails]; unfold spent0; lia.
Qed.
End Paths.

Lemma add_even : closed even add2.
Proof. intros n [m e]. exists (S m). unfold add2. lia. Qed.
Lemma down_even f g : closed even f -> closed even g -> forall i, closed even (down f g i).
Proof.
 intros h u i. induction i as [|i IH];[exact u|].
 intros x he. apply IH. exact (kept _ _ e_zero h (S i) x he).
Qed.
Definition c_one n := 8*n+20.
Definition r_one n := 4*n+10.
Definition diag n := down add2 add2 n 0.
Definition wait_odd n := tails add2 c_one r_one n 0.

Lemma odd_call n z :
  runs body (wait_odd n) (X (S (2*n)) 0 (R z)) (X 0 (diag n) z).
Proof.
  replace (S (2*n)) with (2*n+1) by lia.
  exact (run_r add2 c_one 1 e_zero add_even
       one_v add2 r_one z (fun x=>X 0 x z) (fun k =>one_r k z) n 0 e_zero).
Qed.
Lemma diag_even n : even (diag n).
Proof. exact (down_even _ _ add_even add_even n 0 e_zero). Qed.
Print Assumptions odd_call.
Print Assumptions diag_even.
