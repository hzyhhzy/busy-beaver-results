From Higher Require Export Core.

Definition standard (q:State) (b:bool) :=
  match q,b with
 | A,false => right true B | A,true => left true C
 | B,false => right false D | B,true => right true E
 | C,false => right true F | C,true => left false G
 | D,false => left true D | D,true => left true H
 | E,false => right true D | E,true => left true C
 | F,false => right false I | F,true => left false J
 | G,false => left true C | G,true => left false K
 | H,false => left false L | H,true => left false H
 | I,false => right true I | I,true => right true A
 | J,false => right false H | J,true => left false Mm
 | K,false => left false C | K,true => left false C
 | L,false => right true J | L,true => left false J
 | Mm,false => left false Nn | Mm,true => left true Mm
 | Nn,false => right true I | Nn,true => right true Z
  | Z,_ => right false Z
  end.

Definition treble (q:State) (b:bool) :=
  match q,b with
 | A,false => right true A | A,true => right true I
 | B,false => right true L | B,true => left false C
 | C,false => left true B | C,true => left false Mm
 | D,false => left false E | D,true => left true D
 | E,false => right true A | E,true => right true Z
 | F,false => right true G | F,true => left false G
 | G,false => right false H | G,true => left false D
 | H,false => left false F | H,true => left false H
 | I,false => right true J | I,true => left true B
 | J,false => right false K | J,true => right true Nn
 | K,false => left true K | K,true => left true H
 | L,false => right false A | L,true => left false G
 | Mm,false => left false B | Mm,true => left false B
 | Nn,false => right true K | Nn,true => left true B
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => I | B => C | C => G | D => Mm | E => Nn | F => L | G => J | H => H | I => A | J => B | K => D | L => F | Mm => K | Nn => E | Z => Z end.
Lemma code : isocode treble standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Local Notation t := treble.

(* Raw format: j rank bits, separator, 3n+3 data bits and command tape.
   The represented data include the one currently read by A. *)
Definition v z := zeros 3 z.
Definition r z := c0 (c1 (c1 z)).
Definition vv k z := zeros (3*k) z.
Definition cap z := ones 3 z.
Definition seg3 j n := ones (3*n+2) (c0 (ones j nil)).
Definition X j n z := CR (seg3 j n) A (c1 z).
Definition ut3 n := 6*n+9.
Definition call j f p := forall n z,runs t (p n) (X j n (v z)) (X j (f n) z).
Definition arm := c0 (c1 nil).
Definition tail := c0 (c0 (c1 (c1 nil))).

Lemma a0 l z : runs t 1 (CR l A (c0 z)) (CR (c1 l) A z).
Proof. destruct z;reflexivity. Qed.
Lemma h1 l z : runs t 1 (CL (c1 l) H z) (CL l H (c0 z)).
Proof. destruct l;reflexivity. Qed.
Lemma h0 l z : runs t 1 (CL (c0 l) H z) (CL l F (c0 z)).
Proof. destruct l;reflexivity. Qed.
Lemma d1 l z : runs t 1 (CL (c1 l) D z) (CL l D (c1 z)).
Proof. destruct l;reflexivity. Qed.
Lemma d0 z : runs t 3 (CL nil D z) (CR (ones 2 nil) A z).
Proof. destruct z;reflexivity. Qed.
Lemma f11 l z : runs t 2 (CL (c1 (c1 l)) F z) (CL l D (c0 (c0 z))).
Proof. destruct l;reflexivity. Qed.
Lemma b111 l z : runs t 3 (CL (ones 3 l) B z) (CL l B (zeros 3 z)).
Proof. destruct l;reflexivity. Qed.
Lemma b0 l z : runs t 2 (CL (c0 l) B (c0 z)) (CR (c0 (c1 l)) A z).
Proof. destruct l,z;reflexivity. Qed.
Lemma a11 l z : runs t 2 (CR l A (c1 (c1 z))) (CL (c1 l) B (c1 z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma a1000 l z : runs t 6 (CR l A (c1 (v z))) (CL (c1 l) H (cap z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma a1011 l z : runs t 4 (CR l A (c1 (r z))) (CL (ones 3 l) B (c1 z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma a10100 l : runs t 6 (CR l A (c1 arm)) (CL (ones 3 l) H (ones 2 nil)).
Proof. destruct l;reflexivity. Qed.
Lemma a10011 l : runs t 7 (CR l A (c1 tail)) (CL l D (zeros 3 (ones 2 nil))).
Proof. destruct l;reflexivity. Qed.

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
Lemma foldD k z : runs t (k+3) (CL (ones k nil) D z) (CR (ones 2 nil) A (ones k z)).
Proof. via (scanD k nil z). last (d0 _). all:reflexivity. Qed.

Lemma data j n : c1 (seg3 j n) = ones (3*S n) (c0 (ones j nil)).
Proof. unfold seg3. replace (3*S n) with (S (3*n+2)) by lia. reflexivity. Qed.
Lemma inc j n z : runs t (ut3 n) (X j n (U z)) (X (S j) n z).
Proof.
  via (a11 (seg3 j n) z). rewrite data.
  via (scanB (S n) (c0 (ones j nil)) (c1 z)).
  replace (3*S n) with (S(3*n+2)) by lia.
  via (b0 (ones j nil) (zeros (3*n+2) (c1 z))).
  last (scanA _ _ _). all:unfold ut3;lia.
Qed.
Lemma incs k j n z : runs t (k*ut3 n) (X j n (ones k z)) (X (k+j) n z).
Proof.
  revert j. induction k;intro j;[reflexivity|].
  via (inc j n (ones k z)). replace (S k+j) with (k+S j) by lia.
  last (IHk _). all:lia.
Qed.
Lemma incs0 k n z : runs t (k*ut3 n) (X 0 n (ones k z)) (X k n z).
Proof. pose proof (incs k 0 n z). now rewrite Nat.add_0_r in H. Qed.
Lemma erase j n z : runs t (3*n+10) (X j n (v z))
    (CL (ones j nil) F (zeros (3*n+4) (cap z))).
Proof.
  via (a1000 (seg3 j n) z). rewrite data.
  via (scanH (3*S n) (c0 (ones j nil)) (cap z)).
  replace (3*n+4) with (S(3*S n)) by lia. last (h0 _ _). all:lia.
Qed.
Lemma each j n z : runs t (3*n+j+15) (X (S(S j)) n (v z))
    (CR (ones 2 nil) A (ones j (vv (n+2) (cap z)))).
Proof.
  via (erase (S(S j)) n z). via (f11 (ones j nil) _).
  unfold vv. replace (3*(n+2)) with (S(S(3*n+4))) by lia.
  last (foldD j _). all:lia.
Qed.
Lemma pos j n z : runs t (3*n+j+16) (X (S(S(S j))) n (v z))
    (X 0 0 (ones j (vv (n+2) (cap z)))).
Proof. last (each (S j) n z). lia. Qed.
Definition pt n := 18*n+63.
Lemma base : call 2 add2 pt.
Proof.
  intros n z. via (each 0 n z).
  via (scanA (3*(n+2)) (ones 2 nil) (cap z)).
  rewrite ones_cat. last (incs0 2 (n+2) z). all:unfold pt,ut3;lia.
Qed.
Lemma vs_more k z : vv (S k) z = vv k (v z).
Proof. unfold vv,v. rewrite zeros_cat. f_equal;lia. Qed.
Lemma calls j f p : call j f p -> forall k n z,
  runs t (spent f p k n) (X j n (vv k z)) (X j (Nat.iter k f n) z).
Proof.
  intros step k n. induction k;intro z;[reflexivity|].
  rewrite vs_more. via (IHk (v z)). last (step _ _). all:reflexivity.
Qed.
Definition up j (f p:nat->nat) n :=
  3*n+10*j+43+18*Nat.iter (n+2) f 0 + spent f p (n+2) 0.
Fixpoint costs (f p:nat->nat) b i :=
  match i with
  | 0 => p
  | S k => up (3*k+b) (tower f k) (costs f p b k)
  end.
Lemma raise j f p : call j f p ->
    call (S(S(S j))) (fun n => Nat.iter (n+2) f 0) (up j f p).
Proof.
  intros small n z. via (pos j n z). via (incs0 j 0 (vv (n+2) (cap z))).
  via (calls j f p small (n+2) 0 (cap z)).
  last (incs 3 j (Nat.iter (n+2) f 0) z). all:unfold up,ut3;lia.
Qed.
Lemma chain b f p : call b f p -> forall k,
    call (3*k+b) (tower f k) (costs f p b k).
Proof.
  intros h k. induction k;[exact h|].
  replace (3*S k+b) with (S(S(S(3*k+b)))) by lia. exact (raise _ _ _ IHk).
Qed.

(* The 0 and 1 levels both reach F above a long zero interval.
   Each F/G/H bounce consumes one zero and leaves one new rank bit.
   At the first one it erases a four-zero gap and returns through D. *)
Lemma f00 l z : runs t 3 (CL (c0 l) F (c0 (c0 z)))
     (CL (c0 (c1 l)) F (c0 z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma scanF k l z : runs t (3*k) (CL (c0 l) F (zeros (S k) z))
     (CL (c0 (ones k l)) F (c0 z)).
Proof.
  revert l. induction k;intro l;[reflexivity|].
  via (f00 l (zeros k z)). cbn [ones]. rewrite <-c1_comm. last (IHk _). all:lia.
Qed.
Lemma f_end l z : runs t 6 (CL (c0 (c1 l)) F (c0 (c1 z))) (CL l D (zeros 4 z)).
Proof. destruct l,z;reflexivity. Qed.
Lemma f_one z : runs t 3 (CL (c1 nil) F z) (CL nil F (c0 z)).
Proof. destruct z;reflexivity. Qed.
Lemma diag k z : runs t (4*k+16) (CL nil F (zeros (k+3) (c1 z)))
     (X 0 0 (ones k (zeros 4 z))).
Proof.
  replace (k+3) with (S(S(S k))) by lia.
  via (scanF (S(S k)) nil (c1 z)).
  via (f_end (ones (S k) nil) z). last (foldD (S k) _). all:lia.
Qed.
Lemma low0 n z : runs t (15*n+30) (X 0 n (v z))
     (X 0 0 (ones (3*n+1) (v (r z)))).
Proof.
  via (erase 0 n z). replace (3*n+4) with (3*n+1+3) by lia.
  last (diag (3*n+1) (c1 (c1 z))). all:lia.
Qed.
Lemma low1 n z : runs t (15*n+37) (X 1 n (v z))
     (X 0 0 (ones (3*n+2) (v (r z)))).
Proof.
  via (erase 1 n z). via (f_one _).
  change (c0 (zeros (3*n+4) (cap z))) with (zeros (S(3*n+4)) (cap z)).
  replace (S(3*n+4)) with (3*n+2+3) by lia.
  last (diag (3*n+2) (c1 (c1 z))). all:lia.
Qed.

Lemma b110 l z : runs t 3 (CL (c1 (c1 (c0 l))) B z) (CL l B (zeros 3 z)).
Proof. destruct l;reflexivity. Qed.
Lemma b1end z : runs t 7 (CL (c1 nil) B z) (CR (c1 nil) A (zeros 4 z)).
Proof. destruct z;reflexivity. Qed.
Lemma b2end z : runs t 5 (CL (ones 2 nil) B z)
   (CR (c0 (c1 nil)) A (zeros 2 z)).
Proof. destruct z;reflexivity. Qed.
Lemma returning j y z : runs t (3*y+10) (X j y (r z))
   (CL (ones j nil) B (zeros (3*y+6) (c1 z))).
Proof.
  via (a1011 (seg3 j y) z).
  change (ones 3 (seg3 j y)) with (c1 (c1 (c1 (seg3 j y)))).
  rewrite data,<-!c1_comm.
  via (scanB (S y) _ _).
  replace (3*y+6) with (3+3*S y) by lia. rewrite <-zeros_cat.
  last (b110 _ _). all:lia.
Qed.
Lemma return0 n y z : runs t (6*y+6*n+27) (X (3*n+1) y (r z))
   (X 0 (y+n+3) z).
Proof.
  via (returning (3*n+1) y z). rewrite <-ones_cat.
  via (scanB n (c1 nil) _). rewrite zeros_cat. via (b1end _). rewrite zeros_cat.
  via (scanA (4+(3*n+(3*y+6))) (c1 nil) (c1 z)).
  change (c1 nil) with (ones 1 nil) at 1. rewrite ones_cat.
  replace (4+(3*n+(3*y+6))+1) with (3*(y+n+3)+2) by lia.
  last (eq_refl : runs t 0 (X 0 (y+n+3) z) (X 0 (y+n+3) z)). all:lia.
Qed.
Lemma return1 n y z : runs t (6*y+6*n+23) (X (3*n+2) y (r z))
   (X 1 (y+n+2) z).
Proof.
  via (returning (3*n+2) y z). rewrite <-ones_cat.
  via (scanB n (ones 2 nil) _). rewrite zeros_cat. via (b2end _). rewrite zeros_cat.
  replace (2+(3*n+(3*y+6))) with (3*(y+n+2)+2) by lia.
  last (scanA _ _ _). all:lia.
Qed.

(* Three mutually ordered chains. Their exact result functions agree
   with the first two binary chains and a third chain above them. *)
Definition fee2 := costs add2 pt 2.
Definition price1 n := 48*n+78+6*Odd n 0+fee2 n 0.
Definition fee1 := costs baseE price1 1.
Definition extra n := Even n 0+n+3.
Definition price0 n := 48*n+66+6*Even n 0+fee1 n 0.
Definition fee0 := costs extra price0 0.
Lemma chain2 k : call (3*k+2) (Odd k) (fee2 k).
Proof. exact (chain _ _ _ base k). Qed.
Lemma level1 : call 1 baseE price1.
Proof.
  intros n z. via (low1 n z). via (incs0 (3*n+2) 0 _).
  via (chain2 n 0 (r z)). last (return1 n _ z). all:unfold price1,ut3;lia.
Qed.
Lemma chain1 k : call (3*k+1) (Even k) (fee1 k).
Proof. exact (chain _ _ _ level1 k). Qed.
Lemma level0 : call 0 extra price0.
Proof.
  intros n z. via (low0 n z). via (incs0 (3*n+1) 0 _).
  via (chain1 n 0 (r z)). last (return0 n _ z). all:unfold price0,ut3;lia.
Qed.
Lemma chain0 k : call (3*k) (tower extra k) (fee0 k).
Proof. replace (3*k) with (3*k+0) by lia. exact (chain _ _ _ level0 k). Qed.

(* A short tail 01 is followed by an implicit zero. N writes one,
   takes one more fresh cell to the right and initiates an H sweep.
   The two-bit cap, in place of the ordinary three, is essential. *)
Lemma active j n : runs t (3*n+12) (X j n arm)
   (CL (ones j nil) F (zeros (3*n+6) (ones 2 nil))).
Proof.
  via (a10100 (seg3 j n)).
  unfold seg3. rewrite ones_cat.
  via (scanH (3+(3*n+2)) _ _).
  replace (3*n+6) with (S(3+(3*n+2))) by lia.
  last (h0 _ _). all:lia.
Qed.
Lemma restart n : runs t (15*n+40) (X 0 n arm)
   (X 0 0 (ones (3*n+3) (v arm))).
Proof.
  via (active 0 n). replace (3*n+6) with (3*n+3+3) by lia.
  last (diag (3*n+3) (c1 nil)). all:lia.
Qed.
Lemma reload j n : runs t (3*n+j+18) (X (S(S(S j))) n arm)
   (X 0 0 (ones j (vv (n+2) tail))).
Proof.
  via (active (S(S(S j))) n). via (f11 (ones (S j) nil) _).
  change (c0 (c0 (zeros (3*n+6) (ones 2 nil)))) with
         (zeros (S(S(3*n+6))) (ones 2 nil)).
  replace (S(S(3*n+6))) with (3*(n+2)+2) by lia. rewrite <-zeros_cat.
  last (foldD (S j) _). all:lia.
Qed.
Definition terminal j n := At (ones j nil) Z false (ones (3*n+2) (zeros 3 (ones 2 nil))).
Lemma stop j n : runs t (3*n+11) (X (S j) n tail) (terminal (S j) n).
Proof.
  via (a10011 (seg3 (S j) n)). unfold seg3.
  via (scanD (3*n+2) _ _).
  assert (endgame: runs t 2 (CL (c0 (ones (S j) nil)) D
       (ones (3*n+2) (zeros 3 (ones 2 nil)))) (terminal (S j) n)).
  { unfold terminal. replace (3*n+2) with (S(S(3*n))) by lia. reflexivity. }
  last endgame. all:lia.
Qed.
Lemma score_of j n : score (terminal j n) = 3*n+j+4.
Proof.
  unfold terminal,score. cbn [lhs rhs bit digit]. rewrite !count_ones,count_zeros,count_ones.
  cbn [count]. lia.
Qed.
Lemma start : runs t 29 (blank I) (X 0 0 (v arm)).
Proof. reflexivity. Qed.
Lemma seed : runs t 272 (blank I) (X 0 7 arm).
Proof. via start. last (level0 0 arm). all:reflexivity. Qed.
Lemma begin24 : runs t 633 (blank I) (X 24 0 (v arm)).
Proof. via seed. via (restart 7). last (incs0 24 0 (v arm)). all:reflexivity. Qed.

(* After the second 01 the rank drops from 24 to 21. The new batch
   consists of n+2 calls at rank 21. The 0011 at the end halts. *)
Definition charge n := 3*n+39+21*ut3 0+
   spent (tower extra 7) (fee0 7) (n+2) 0+(3*tower extra 8 n+11).
Definition first := tower extra 8 0.
Definition value := tower extra 8 first.
Definition total := 633+fee0 8 0+charge first.
Definition result := 3*value+25.

Lemma ending n : runs t (charge n) (X 24 n arm) (terminal 21 (tower extra 8 n)).
Proof.
  via (reload 21 n). via (incs0 21 0 (vv (n+2) tail)).
  via (calls 21 (tower extra 7) (fee0 7) (chain0 7) (n+2) 0 tail).
  last (stop 20 (tower extra 8 n)). all:unfold charge;lia.
Qed.
Local Opaque extra price0.
Lemma raw : runs t total (blank I) (terminal 21 value).
Proof.
  exact (cat (cat begin24 (chain0 8 0 arm)) (ending first)).
Qed.
Definition finish14 := translate rename false (terminal 21 value).
Theorem normal : runs standard total (blank A) finish14.
Proof. exact (trans_run code raw). Qed.
Local Opaque value first total.
Theorem halt : state finish14 = Z /\ score finish14 = result /\ result <= total.
Proof.
  assert (full:score finish14=result).
  { unfold finish14. rewrite trans_score,score_of. exact (eq_sym (Nat.add_assoc (3*value) 21 4)). }
  split;[reflexivity|]. split;[assumption|].
  pose proof (time_score normal). rewrite full in H.
  exact H.
Qed.
Theorem unique n d : runs standard n (blank A) d -> state d=Z -> n=total.
Proof. intros h q. exact (exact_halt normal (proj1 halt) h q). Qed.
Print Assumptions chain0.
Print Assumptions begin24.
Print Assumptions raw.
Print Assumptions normal.
Print Assumptions halt.
Print Assumptions unique.
