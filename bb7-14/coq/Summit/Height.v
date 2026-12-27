From Summit Require Export Net.
From Wiki Require Export Scale.

(* The machine's third chain has base W_0(n)=Even n 0+n+3.
   The comparison with the upper-case hierarchy needs the n=0 case. *)
Lemma fast0 : fast 2 extra. Proof. unfold fast,extra. intros;lia. Qed.
Lemma dom0 : dominates 0 extra Fww.
Proof.
  intros x [|v] Hx.
  - assert (x=0) by lia. subst x. cbn. lia.
  - unfold extra. pose proof (even_diag x (S v) 0 ltac:(lia)). lia.
Qed.
Lemma tier k x n : 2*x<=n -> 2*rise Fww k x<=tower extra k n.
Proof.
  intros h. pose proof (tower_dom _ _ fast0 dom0 k x n ltac:(lia)). lia.
Qed.
Local Opaque extra Fww.
Lemma step_bound k : 2*rise Fww k (S k) <= tower extra (S k) 0.
Proof.
  change (2*rise Fww k (S k)<=tower extra k (tower extra k 0)).
  apply tier. pose proof (tower_start extra k fast0). lia.
Qed.
Lemma first_big : 2*rise Fww 7 8<=first.
Proof. exact (step_bound 7). Qed.
Lemma value_big x : 2*x<=first -> 2*rise Fww 8 x<=value.
Proof. exact (tier 8 x first). Qed.

Local Opaque first value Fww.
Theorem strong x : 2*x<=first -> 6*rise Fww 8 x+25<=result.
Proof. intro h. unfold result. pose proof (value_big x h). lia. Qed.
Theorem lower : 6*rise Fww 8 (rise Fww 7 8)+25<=result.
Proof. apply strong;exact first_big. Qed.

(* The lowercase hierarchy uses x applications, not x+1. *)
Lemma below k x y : x<=y -> rank twice k x <= rise Fww k y.
Proof.
  apply below_rank; [intro n;apply below_twice;lia|exact Fww_mono|exact Fww_fast].
Qed.
Theorem wiki_lower : 6*rank twice 8 (rank twice 7 8)+25<=result.
Proof.
  eapply Nat.le_trans;[|exact lower]. apply Nat.add_le_mono_r. apply Nat.mul_le_mono_l.
  apply below. apply below. lia.
Qed.
Theorem blank14 :
  runs standard total (blank A) finish14 /\ state finish14=Z /\
  score finish14=result /\ 6*rank twice 8 (rank twice 7 8)+25<=result /\ result<=total.
Proof.
  split;[exact normal|]. destruct halt as [hz [he ht]]. exact (conj hz (conj he (conj wiki_lower ht))).
Qed.
Print Assumptions strong.
Print Assumptions lower.
Print Assumptions wiki_lower.
Print Assumptions blank14.
