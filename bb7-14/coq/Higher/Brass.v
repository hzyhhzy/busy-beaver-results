From Higher Require Export Core.

Definition brass (q:State) (b:bool) :=
  match q,b with
  | A,false => right true A | A,true => right true I
  | B,false => right false H | B,true => left false C
  | C,false => right true B | C,true => left false Mm
  | D,false => left false K | D,true => left true D
  | E,false => right true E | E,true => right false L
  | F,false => right true E | F,true => left false G
  | G,false => right true E | G,true => left false D
  | H,false => right false K | H,true => left false H
  | I,false => right true J | I,true => left true B
  | J,false => left true K | J,true => left true H
  | K,false => left false A | K,true => left true Nn
  | L,false => right true Z | L,true => left true Mm
  | Mm,false => left false F | Mm,true => left false B
  | Nn,false => left false D | Nn,true => left true Mm
  | Z,_ => right false Z
  end.
Definition standard (q:State) (b:bool) :=
  match q,b with
  | A,false => left true B | A,true => left true I
  | B,false => left false C | B,true => left true E
  | C,false => right true C | C,true => right true D
  | D,false => right true A | D,true => left true G
  | E,false => left false J | E,true => left true F
  | F,false => left false K | F,true => left false G
  | G,false => right false I | G,true => left false H
  | H,false => right true G | H,true => left false F
  | I,false => right false B | I,true => left false I
  | J,false => left false B | J,true => left true J
  | K,false => right true L | K,true => left false Nn
  | L,false => right true L | L,true => right false Mm
  | Mm,false => right true Z | Mm,true => left true F
  | Nn,false => right true L | Nn,true => left false J
  | Z,_ => right false Z
  end.
Definition rename q :=
  match q with
  | A => C | B => G | C => H | D => J | E => L | F => K | G => Nn | H => I | I => D | J => A | K => B | L => Mm | Mm => F | Nn => E
  | Z => Z end.
Lemma code : isocode brass standard rename false.
Proof. constructor; [reflexivity|intros [];discriminate || contradiction|intros [] [] Hq;reflexivity || contradiction]. Qed.
Local Notation t := brass.

(* 6n+4 ones carry the data. The left-hand block of j ones carries
   the rank. Apart from the blank launch and the final halt, all
   instructions below have arbitrary continuations. *)
Definition r z := c0 (c1 (c1 z)).
Definition cap z := ones 3 z.
Definition body j n := ones (6*n+3) (c0 (ones j nil)).
Definition X j n z := CR (body j n) A (c1 z).
Definition ticks n := 12*n+13.
Definition call j f p := forall n z,runs t (p n) (X j n (V z)) (X j (f n) z).

Lemma a0 l z : runs t 1 (CR l A (c0 z)) (CR (c1 l) A z).
Proof. destruct z;reflexivity. Qed.
Lemma h1 l z : runs t 1 (CL (c1 l) H z) (CL l H (c0 z)).
Proof. destruct l;reflexivity. Qed.
Lemma d1 l z : runs t 1 (CL (c1 l) D z) (CL l D (c1 z)).
Proof. destruct l;reflexivity. Qed.
Lemma d0 z : runs t 5 (CL nil D z) (CR (ones 3 nil) A z).
Proof. destruct z;reflexivity. Qed.
Lemma f11 l z : runs t 2 (CL (c1 (c1 l)) F z) (CL l D (c0 (c0 z))).
Proof. destruct l;reflexivity. Qed.
Lemma b111 l z : runs t 3 (CL (ones 3 l) B z) (CL l B (zeros 3 z)).
Proof. destruct l;reflexivity. Qed.
Lemma m111 l z : runs t 3 (CL (ones 3 l) Mm z) (CL l Mm (zeros 3 z)).
Proof. destruct l;reflexivity. Qed.
Lemma m0 l z : runs t 1 (CL (c0 l) Mm z) (CL l F (c0 z)).
Proof. destruct l;reflexivity. Qed.
Lemma carry l z : runs t 5 (CL (c1 (c0 l)) B (c0 (c0 z))) (CR (c0 (c1 l)) A (c0 (c0 z))).
Proof. destruct l,z;reflexivity. Qed.
Lemma a11 l z : runs t 2 (CR l A (c1 (c1 z))) (CL (c1 l) B (c1 z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma a100 l z : runs t 5 (CR l A (c1 (V z))) (CL l Mm (cap z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma a1011 l z : runs t 3 (CR l A (c1 (r z))) (CL (ones 2 l) H (ones 2 z)).
Proof. destruct l,z;reflexivity. Qed.

Lemma scanA k l z : runs t k (CR l A (zeros k z)) (CR (ones k l) A z).
Proof.
  revert l. induction k;intro l;[reflexivity|].
  via (a0 l (zeros k z)). cbn [ones]. rewrite <-c1_comm. last (IHk _). all:lia.
Qed.
Lemma scanB k l z : runs t (3*k) (CL (ones (3*k) l) B z) (CL l B (zeros (3*k) z)).
Proof.
  revert z. induction k;intro z;[reflexivity|].
  replace (3*S k) with (S(S(S(3*k)))) by lia.
  via (b111 (ones (3*k) l) z). cbn [zeros]. rewrite <-!c0_comm.
  last (IHk _). all:lia.
Qed.
Lemma scanM k l z : runs t (3*k) (CL (ones (3*k) l) Mm z) (CL l Mm (zeros (3*k) z)).
Proof.
  revert z. induction k;intro z;[reflexivity|].
  replace (3*S k) with (S(S(S(3*k)))) by lia.
  via (m111 (ones (3*k) l) z). cbn [zeros]. rewrite <-!c0_comm.
  last (IHk _). all:lia.
Qed.
Lemma scanH k l z : runs t k (CL (ones k l) H z) (CL l H (zeros k z)).
Proof.
  revert z. induction k;intro z;[reflexivity|].
  via (h1 (ones k l) z). cbn [zeros]. rewrite <-c0_comm. last (IHk _). all:lia.
Qed.
Lemma scanD k l z : runs t k (CL (ones k l) D z) (CL l D (ones k z)).
Proof.
  revert z. induction k;intro z;[reflexivity|].
  via (d1 (ones k l) z). cbn [ones]. rewrite <-c1_comm. last (IHk _). all:lia.
Qed.
Lemma foldD k z : runs t (k+5) (CL (ones k nil) D z) (CR (ones 3 nil) A (ones k z)).
Proof. via (scanD k nil z). last (d0 _). all:reflexivity. Qed.

Lemma data j n : body j n = ones (3*(2*n+1)) (c0 (ones j nil)).
Proof. unfold body. replace (3*(2*n+1)) with (6*n+3) by lia. reflexivity. Qed.
Lemma inc j n z : runs t (ticks n) (X j n (U z)) (X (S j) n z).
Proof.
  via (a11 (body j n) z). rewrite data,<-c1_comm.
  via (scanB (2*n+1) (c1 (c0 (ones j nil))) (c1 z)).
  replace (3*(2*n+1)) with (S(S(6*n+1))) by lia.
  via (carry (ones j nil) (zeros (6*n+1) (c1 z))).
  unfold X,body. replace (6*n+3) with (S(S(6*n+1))) by lia.
  last (scanA (S(S(6*n+1))) _ _). all:unfold ticks;lia.
Qed.
Lemma incs k j n z : runs t (k*ticks n) (X j n (ones k z)) (X (k+j) n z).
Proof.
  revert j. induction k;intro j;[reflexivity|].
  via (inc j n (ones k z)). replace (S k+j) with (k+S j) by lia.
  last (IHk _). all:lia.
Qed.
Lemma incs0 k n z : runs t (k*ticks n) (X 0 n (ones k z)) (X k n z).
Proof. pose proof (incs k 0 n z). now rewrite Nat.add_0_r in H. Qed.

Lemma erase j n z : runs t (6*n+9) (X j n (V z))
    (CL (ones j nil) F (zeros (6*n+4) (cap z))).
Proof.
  via (a100 (body j n) z). rewrite data.
  via (scanM (2*n+1) _ (cap z)).
  replace (6*n+4) with (S(3*(2*n+1))) by lia. last (m0 _ _). all:lia.
Qed.
Lemma each j n z : runs t (6*n+j+16) (X (S(S j)) n (V z))
    (CR (ones 3 nil) A (ones j (vs (3*n+3) (cap z)))).
Proof.
  via (erase (S(S j)) n z). via (f11 (ones j nil) _).
  unfold vs. replace (2*(3*n+3)) with (S(S(6*n+4))) by lia.
  last (foldD j _). all:lia.
Qed.
Lemma pos j n z : runs t (6*n+j+17) (X (S(S(S j))) n (V z))
    (X 0 0 (ones j (vs (3*n+3) (cap z)))).
Proof. last (each (S j) n z). lia. Qed.
Definition pt n := 36*n+72.
Lemma base : call 2 S pt.
Proof.
  intros n z. via (each 0 n z).
  via (scanA (2*(3*n+3)) (ones 3 nil) (cap z)).
  rewrite ones_cat.
  replace (2*(3*n+3)+3) with (6*S n+3) by lia.
  last (incs0 2 (S n) z). all:unfold pt,ticks;lia.
Qed.
Lemma calls j f p : call j f p -> forall k n z,
  runs t (spent f p k n) (X j n (vs k z)) (X j (Nat.iter k f n) z).
Proof.
  intros step k n. induction k;intro z;[reflexivity|].
  rewrite vs_more. via (IHk (V z)). last (step _ _). all:reflexivity.
Qed.
Fixpoint bands (f:nat->nat) i n :=
  match i with
  | 0 => f n
  | S k => Nat.iter (3*n+3) (bands f k) 0
  end.
Definition up j (f p:nat->nat) n :=
  6*n+14*j+56+36*Nat.iter (3*n+3) f 0 + spent f p (3*n+3) 0.
Fixpoint costs (f p:nat->nat) b i :=
  match i with
  | 0 => p
  | S k => up (3*k+b) (bands f k) (costs f p b k)
  end.
Lemma raise j f p : call j f p ->
    call (S(S(S j))) (fun n => Nat.iter (3*n+3) f 0) (up j f p).
Proof.
  intros small n z. via (pos j n z). via (incs0 j 0 (vs (3*n+3) (cap z))).
  via (calls j f p small (3*n+3) 0 (cap z)).
  last (incs 3 j (Nat.iter (3*n+3) f 0) z). all:unfold up,ticks;lia.
Qed.
Lemma chain b f p : call b f p -> forall k,
    call (3*k+b) (bands f k) (costs f p b k).
Proof.
  intros h k. induction k;[exact h|].
  replace (3*S k+b) with (S(S(S(3*k+b)))) by lia. exact (raise _ _ _ IHk).
Qed.

(* F and G have a common blank transition. E fills zeros. At a one
   it must see a second one before it erases the two preceding ones. *)
Lemma e0 l z : runs t 1 (CR l E (c0 z)) (CR (c1 l) E z).
Proof. destruct z;reflexivity. Qed.
Lemma scanE k l z : runs t k (CR l E (zeros k z)) (CR (ones k l) E z).
Proof.
  revert l. induction k;intro l;[reflexivity|].
  via (e0 l (zeros k z)). cbn [ones]. rewrite <-c1_comm. last (IHk _). all:lia.
Qed.
Lemma e_end l z : runs t 5 (CR (ones 2 l) E (c1 (c1 z))) (CL l D (zeros 3 (c1 z))).
Proof. destruct l,z;reflexivity. Qed.
Lemma diag k z : runs t (2*k+13) (CR (c1 nil) E (zeros (k+2) (cap z)))
     (X 0 0 (ones k (V (r z)))).
Proof.
  via (scanE (k+2) (c1 nil) (cap z)). rewrite c1_comm.
  replace (k+2) with (S(S k)) by lia.
  via (e_end (ones (S k) nil) (c1 z)). last (foldD (S k) _). all:lia.
Qed.
Lemma low0 n z : runs t (18*n+27) (X 0 n (V z))
     (X 0 0 (ones (6*n+2) (V (r z)))).
Proof.
  via (erase 0 n z).
  assert (f0 : runs t 1 (CL nil F (zeros (6*n+4) (cap z)))
      (CR (c1 nil) E (zeros (6*n+4) (cap z)))) by reflexivity.
  via f0. replace (6*n+4) with (6*n+2+2) by lia.
  last (diag (6*n+2) z). all:lia.
Qed.
Lemma low1 n z : runs t (18*n+30) (X 1 n (V z))
     (X 0 0 (ones (6*n+3) (V (r z)))).
Proof.
  via (erase 1 n z).
  assert (g0 : runs t 2 (CL (ones 1 nil) F (zeros (6*n+4) (cap z)))
      (CR (c1 nil) E (zeros (S(6*n+4)) (cap z)))) by reflexivity.
  via g0. replace (S(6*n+4)) with (6*n+3+2) by lia.
  last (diag (6*n+3) z). all:lia.
Qed.

(* R joins the rank and data blocks and then tests the resulting
   length modulo three, using the same cycle as the one-bit increment. *)
Lemma turn l z : runs t 2 (CL (c0 l) H (c0 z)) (CR l A (c0 (c0 z))).
Proof. destruct l,z;reflexivity. Qed.
Lemma plain z : runs t 3 (CL nil B (c0 (c0 z))) (CR nil A (c0 (c0 z))).
Proof. destruct z;reflexivity. Qed.
Lemma returning j n z : runs t (12*n+18) (X j n (r z))
    (CL (ones (6*n+7+j) nil) B (c1 z)).
Proof.
  via (a1011 (body j n) z). unfold body. rewrite ones_cat.
  via (scanH (2+(6*n+3)) _ _).
  replace (2+(6*n+3)) with (S(6*n+4)) by lia.
  via (turn (ones j nil) (zeros (6*n+4) (ones 2 z))).
  via (scanA (S(S(6*n+4))) (ones j nil) (ones 2 z)). rewrite ones_cat.
  replace (6*n+7+j) with (S(S(S(6*n+4))+j)) by lia.
  last (a11 _ _). all:lia.
Qed.
Lemma return0 n y z : runs t (24*y+12*n+39) (X (6*n+2) y (r z))
   (X 0 (y+n+1) z).
Proof.
  via (returning (6*n+2) y z).
  replace (6*y+7+(6*n+2)) with (3*(2*y+2*n+3)) by lia.
  via (scanB (2*y+2*n+3) nil _).
  replace (3*(2*y+2*n+3)) with (S(S(6*(y+n+1)+1))) by lia.
  via (plain (zeros (6*(y+n+1)+1) (c1 z))).
  unfold X,body. replace (6*(y+n+1)+3) with (S(S(6*(y+n+1)+1))) by lia.
  last (scanA (S(S(6*(y+n+1)+1))) nil _). all:lia.
Qed.
Lemma return1 n y z : runs t (24*y+12*n+41) (X (6*n+3) y (r z))
   (X 1 (y+n+1) z).
Proof.
  via (returning (6*n+3) y z).
  replace (6*y+7+(6*n+3)) with (3*(2*y+2*n+3)+1) by lia. rewrite <-ones_cat.
  via (scanB (2*y+2*n+3) (c1 nil) _).
  replace (3*(2*y+2*n+3)) with (S(S(6*(y+n+1)+1))) by lia.
  via (carry nil (zeros (6*(y+n+1)+1) (c1 z))).
  unfold X,body. replace (6*(y+n+1)+3) with (S(S(6*(y+n+1)+1))) by lia.
  last (scanA (S(S(6*(y+n+1)+1))) (c0 (c1 nil)) _). all:lia.
Qed.

Lemma toE z : runs t 4 (CL (ones 2 nil) B z) (CR (c1 nil) E (zeros 3 z)).
Proof. destruct z;reflexivity. Qed.
Lemma returning_extra j n z : runs t (18*n+3*j+28) (X (3*j+1) n (r z))
   (CR (c1 nil) E (zeros (6*n+3*j+9) (c1 z))).
Proof.
  via (returning (3*j+1) n z).
  replace (6*n+7+(3*j+1)) with (3*(2*n+j+2)+2) by lia. rewrite <-ones_cat.
  via (scanB (2*n+j+2) (ones 2 nil) _).
  replace (6*n+3*j+9) with (3+3*(2*n+j+2)) by lia. rewrite <-zeros_cat.
  last (toE _). all:lia.
Qed.
Definition arm := r (ones 2 nil).
Lemma reload n : runs t (30*n+64) (X 4 n arm)
     (X 0 0 (ones (6*n+10) (V (r nil)))).
Proof.
  via (returning_extra 1 n (ones 2 nil)).
  replace (6*n+3*1+9) with (6*n+10+2) by lia.
  last (diag (6*n+10) nil). all:lia.
Qed.
Definition terminal j n := At (c1 (c0 (ones (6*n+3*j+10) nil))) Z false nil.
Lemma stop j n : runs t (24*n+6*j+39) (X (3*j+1) n (r nil)) (terminal j n).
Proof.
  via (returning_extra j n nil). via (scanE (6*n+3*j+9) _ _).
  rewrite c1_comm.
  unfold terminal. replace (6*n+3*j+10) with (S(6*n+3*j+9)) by lia.
  assert (endE : runs t 2 (CR (c1 (ones (6*n+3*j+9) nil)) E (c1 nil))
      (At (c1 (c0 (ones (S(6*n+3*j+9)) nil))) Z false nil)) by reflexivity.
  last endE. all:lia.
Qed.
Lemma score_of j n : Tape.score (terminal j n) = 6*n+3*j+11.
Proof.
  unfold terminal,Tape.score. cbn [lhs rhs bit digit]. cbn [count].
  rewrite count0,count_ones. cbn [count]. lia.
Qed.
Lemma start : runs t 123 (blank J) (X 4 0 (V arm)).
Proof. reflexivity. Qed.

(* The rank classes close in order 2, 0, 1. There is no call to an
   unproved rank in the next chain. *)
Definition fee2 := costs S pt 2.
Definition base0 n := bands S (2*n) 0+n+1.
Definition price0 n := 108*n+92+24*bands S (2*n) 0 + fee2 (2*n) 0.
Definition fee0 := costs base0 price0 0.
Definition base1 n := bands base0 (2*n+1) 0+n+1.
Definition price1 n := 108*n+110+24*bands base0 (2*n+1) 0 + fee0 (2*n+1) 0.
Definition fee1 := costs base1 price1 1.
Lemma chain2 k : call (3*k+2) (bands S k) (fee2 k).
Proof. exact (chain _ _ _ base k). Qed.
Lemma level0 : call 0 base0 price0.
Proof.
  intros n z. via (low0 n z). via (incs0 (6*n+2) 0 _).
  pose proof (chain2 (2*n)) as src.
  replace (3*(2*n)+2) with (6*n+2) in src by lia.
  via (src 0 (r z)). last (return0 n _ z). all:unfold price0,ticks;lia.
Qed.
Lemma chain0 k : call (3*k) (bands base0 k) (fee0 k).
Proof. replace (3*k) with (3*k+0) by lia. exact (chain _ _ _ level0 k). Qed.
Lemma level1 : call 1 base1 price1.
Proof.
  intros n z. via (low1 n z). via (incs0 (6*n+3) 0 _).
  pose proof (chain0 (2*n+1)) as src.
  replace (3*(2*n+1)) with (6*n+3) in src by lia.
  via (src 0 (r z)). last (return1 n _ z). all:unfold price1,ticks;lia.
Qed.
Lemma chain1 k : call (3*k+1) (bands base1 k) (fee1 k).
Proof. exact (chain _ _ _ level1 k). Qed.

Definition charge n := 30*n+64 + (6*n+10)*ticks 0 +
    fee1 (2*n+3) 0 + (24*bands base1 (2*n+3) 0+6*(2*n+3)+39).
Lemma ending n : runs t (charge n) (X 4 n arm)
    (terminal (2*n+3) (bands base1 (2*n+3) 0)).
Proof.
  via (reload n). via (incs0 (6*n+10) 0 _).
  replace (6*n+10) with (3*(2*n+3)+1) by lia.
  via (chain1 (2*n+3) 0 (r nil)). last (stop (2*n+3) _).
  all:unfold charge,ticks;lia.
Qed.
Definition seed := bands base1 1 0.
Definition height := 6*seed+10.
Definition result := bands base1 (2*seed+3) 0.
Definition elapsed := 123 + fee1 1 0 + charge seed.
Definition score := 6*result+6*seed+20.
Local Opaque base1 price1.
Lemma raw : runs t elapsed (blank J) (terminal (2*seed+3) result).
Proof.
  exact (cat (cat start (chain1 1 0 arm)) (ending (bands base1 1 0))).
Qed.
Definition finish14 := translate rename false (terminal (2*seed+3) result).
Theorem normal : runs standard elapsed (blank A) finish14.
Proof. exact (trans_run code raw). Qed.
Local Opaque elapsed seed result.
Theorem halt : state finish14=Z /\ Tape.score finish14=score /\ score<=elapsed.
Proof.
  assert (full:Tape.score finish14=score).
  { unfold finish14,score. rewrite trans_score,score_of. lia. }
  split;[reflexivity|]. split;[assumption|].
  pose proof (time_score normal). rewrite full in H. exact H.
Qed.
Theorem unique n d : runs standard n (blank A) d -> state d=Z -> n=elapsed.
Proof. intros h q. exact (exact_halt normal (proj1 halt) h q). Qed.

Print Assumptions chain2.
Print Assumptions chain0.
Print Assumptions chain1.
Print Assumptions start.
Print Assumptions raw.
Print Assumptions normal.
Print Assumptions halt.
Print Assumptions unique.
