From Coq Require Export Arith Lia.
Set Implicit Arguments.

(* Bits in each half tape are listed NEAREST FIRST.  The far end is
   implicitly all zero.  The smart constructor c0 removes trailing zeros. *)
Inductive Side : Type := nil | b0 (l:Side) | c1 (l:Side).
Definition c0 l := match l with nil => nil | _ => b0 l end.
Definition top l := match l with c1 _ => true | _ => false end.
Definition pop l := match l with nil => nil | b0 x | c1 x => x end.
Definition push (a:bool) l := if a then c1 l else c0 l.
Lemma top0 l : top (c0 l) = false. Proof. destruct l; reflexivity. Qed.
Lemma pop0 l : pop (c0 l) = l. Proof. destruct l; reflexivity. Qed.

Fixpoint ones k l := match k with 0 => l | S j => c1 (ones j l) end.
Fixpoint zeros k l := match k with 0 => l | S j => c0 (zeros j l) end.
Lemma ones_cat m n l : ones m (ones n l) = ones (m+n) l.
Proof. induction m; cbn; congruence. Qed.
Lemma zeros_cat m n l : zeros m (zeros n l) = zeros (m+n) l.
Proof. induction m; cbn; congruence. Qed.
Lemma c1_comm m l : ones m (c1 l) = c1 (ones m l).
Proof. induction m; cbn; congruence. Qed.
Lemma c0_comm m l : zeros m (c0 l) = c0 (zeros m l).
Proof. induction m; cbn; congruence. Qed.
Lemma zeros_nil m : zeros m nil = nil.
Proof. induction m; cbn; [reflexivity|rewrite IHm; reflexivity]. Qed.

Inductive State : Type := A | B | C | D | E | F | G | H | I | J | K | L | Mm | Nn | Z.
Record conf := At { lhs : Side; state : State; bit : bool; rhs : Side }.
Definition CR l q r := At l q (top r) (pop r).
Definition CL l q r := At (pop l) q (top l) r.
Definition blank q := At nil q false nil.
Inductive action := right (b:bool) (q:State) | left (b:bool) (q:State).
Definition TM := State -> bool -> action.
Definition step (t:TM) c :=
  let l := lhs c in let r := rhs c in
  match t (state c) (bit c) with
  | right b q => CR (push b l) q r
  | left b q => CL l q (push b r)
  end.
Fixpoint exec (t:TM) n c : option conf :=
  match n with
  | 0 => Some c
  | S k => match state c with Z => None | _ => exec t k (step t c) end
  end.
Definition runs (t:TM) n c d := exec t n c = Some d.
Lemma cat t n m c d e :
  runs t n c d -> runs t m d e -> runs t (n+m) c e.
Proof.
  revert c. induction n; intros c Hn Hm.
  - unfold runs in Hn; cbn in Hn. injection Hn as <-. exact Hm.
  - unfold runs in *. cbn [Nat.add exec] in *.
    destruct (state c); try discriminate; eauto.
Qed.
Lemma join t n c d m e k :
  runs t n c d -> runs t m d e -> n + m = k -> runs t k c e.
Proof. intros Hn Hm <-. eauto using cat. Qed.
Lemma finish t n k c d : runs t n c d -> n = k -> runs t k c d.
Proof. intros Hn <-. exact Hn. Qed.
Tactic Notation "via" uconstr(p) := refine (@join _ _ _ _ _ _ _ p _ _); [| try reflexivity].
Tactic Notation "last" uconstr(p) := refine (@finish _ _ _ _ _ p _); try reflexivity.

(* A proof of an exact execution ending at Z also excludes any earlier
   halt, since exec returns None on the next step from Z. *)
Lemma exact_halt t n c d :
  runs t n c d -> state d = Z ->
  forall m e, runs t m c e -> state e = Z -> m = n.
Proof.
  revert c. induction n; intros c Hn Hd m e Hm He.
  - unfold runs in *. cbn in Hn. injection Hn as <-.
    destruct m as [|m]; [reflexivity|]. cbn [exec] in Hm.
    rewrite Hd in Hm. discriminate.
  - unfold runs in *. cbn [exec] in Hn. destruct m as [|m].
    + cbn in Hm. injection Hm as <-. rewrite He in Hn. discriminate.
    + cbn [exec] in Hm. destruct (state c); try discriminate;
        f_equal; eapply IHn; eauto.
Qed.

Definition digit (b:bool) := if b then 1 else 0.
Fixpoint count l := match l with nil => 0 | b0 r => count r | c1 r => S (count r) end.
Definition score c := count (lhs c) + digit (bit c) + count (rhs c).
Lemma count0 l : count (c0 l) = count l. Proof. destruct l; reflexivity. Qed.
Lemma count_push b l : count (push b l) = digit b + count l.
Proof. destruct b; [reflexivity|apply count0]. Qed.
Lemma count_ones m l : count (ones m l) = m + count l.
Proof. induction m; cbn; congruence. Qed.
Lemma count_zeros m l : count (zeros m l) = count l.
Proof. induction m; cbn; [reflexivity|rewrite count0; assumption]. Qed.
Lemma scoreR l q r : score (CR l q r) = count l + count r.
Proof. destruct r; cbn; lia. Qed.
Lemma scoreL l q r : score (CL l q r) = count l + count r.
Proof. destruct l; cbn; lia. Qed.
Lemma step_score t c : score (step t c) <= S (score c).
Proof.
  unfold step. destruct (t (state c) (bit c)) as [b q|b q];
    rewrite ?scoreL, ?scoreR, count_push; unfold score;
    destruct b; cbn [digit]; lia.
Qed.
Lemma time_score t n c d : runs t n c d -> score d <= score c + n.
Proof.
  revert c. induction n; unfold runs in *; intros c Hn.
  - cbn in Hn. injection Hn as <-. lia.
  - cbn [exec] in Hn. pose proof (step_score t c).
    assert (exec t n (step t c) = Some d) by
      (destruct (state c); try discriminate; exact Hn).
    specialize (IHn _ H1). lia.
Qed.

(* Machine isomorphisms. The raw table is transformed to its normalized
   table by a renaming possibly accompanied by a spatial reflection. *)
Definition translate (f:State -> State) (rev:bool) c :=
  if rev then At (rhs c) (f (state c)) (bit c) (lhs c)
  else At (lhs c) (f (state c)) (bit c) (rhs c).
Definition trans_act (f:State -> State) (rev:bool) a :=
  match a with
  | right b q => if rev then left b (f q) else right b (f q)
  | left b q => if rev then right b (f q) else left b (f q)
  end.
Record isocode (t u:TM) (f:State -> State) rev : Prop := {
  tz : f Z = Z;
  tneq : forall q, q <> Z -> f q <> Z;
  tact : forall q b, q <> Z -> u (f q) b = trans_act f rev (t q b)
}.
Section Trans.
  Variables (t u:TM) (f:State -> State) (rev:bool).
  Hypothesis code : isocode t u f rev.
  Lemma trans_step c : state c <> Z ->
    step u (translate f rev c) = translate f rev (step t c).
  Proof.
    destruct c as [l q b r]. cbn. intros Hq. destruct rev;
      unfold step; cbn [translate state bit lhs rhs];
      rewrite (tact code b Hq); destruct (t q b); reflexivity.
  Qed.
  Lemma trans_run n c d : runs t n c d ->
    runs u n (translate f rev c) (translate f rev d).
  Proof.
    revert c. induction n; unfold runs in *; intros c Hn.
    - cbn in Hn. injection Hn as <-. reflexivity.
    - cbn [exec] in *. assert (Hq:state c <> Z)
        by (intro Eq; rewrite Eq in Hn; discriminate).
      assert (H1:exec t n (step t c) = Some d)
         by (destruct (state c); assumption || contradiction).
      assert (H2:state (translate f rev c) <> Z)
         by (destruct rev; exact (tneq code Hq)).
      rewrite trans_step by assumption.
      specialize (IHn _ H1). destruct (state (translate f rev c));
        assumption || contradiction.
  Qed.
End Trans.
Lemma trans_score f rev c : score (translate f rev c) = score c.
Proof. destruct rev; cbn [score translate lhs rhs bit]; unfold score; cbn; lia. Qed.
