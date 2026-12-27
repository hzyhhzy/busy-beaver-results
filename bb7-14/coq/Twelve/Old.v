From Twelve Require Export Charges.

(* The Champions table, followed by the working permutation A <-> G. *)
Definition reference (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true G | A,true => left false H
  | B,false => right true I | B,true => right true C
  | C,false => left false D | C,true => left true A
  | D,false => right false E | D,true => left true D
  | E,false => right true Z | E,true => right true F
  | F,false => left false L | F,true => right false G
  | G,false => right true B | G,true => right true G
  | H,false => left true A | H,true => left true H
  | I,false => right true K | I,true => left false J
  | J,false => right true L | J,true => left true I
  | K,false => left false L | K,true => right false D
  | L,false => left false H | L,true => left true K
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition old (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => right true A
  | B,false => right true I | B,true => right true C
  | C,false => left false D | C,true => left true G
  | D,false => right false E | D,true => left true D
  | E,false => right true Z | E,true => right true F
  | F,false => left false L | F,true => right false A
  | G,false => right true A | G,true => left false H
  | H,false => left true G | H,true => left true H
  | I,false => right true K | I,true => left false J
  | J,false => right true L | J,true => left true I
  | K,false => left false L | K,true => right false D
  | L,false => left false H | L,true => left true K
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition swap q := match q with A => G | G => A | _ => q end.
Lemma old_code : isocode old reference swap false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

(* Both sides are stored nearest cell first. Seen from the left, the
   counter is (10)^p. The empty counter has an implicit leading zero. *)
Fixpoint blocks p := match p with 0 => nil | S k => c0 (c1 (blocks k)) end.
Fixpoint pairs p z := match p with 0 => z | S k => c1 (c0 (pairs k z)) end.
Definition xx p a z := CL (blocks p) H (ones a (c0 z)).
Definition cc p a z := CR (ones a (blocks p)) A (c0 z).
Definition yy p a z := CR (ones a (blocks p)) I z.
Lemma blocks0 p : c0 (pop (blocks p)) = blocks p.
Proof. destruct p; reflexivity. Qed.
Lemma add_pair k z : pairs k (c1 (c0 z)) = c1 (c0 (pairs k z)).
Proof. induction k; cbn [pairs]; congruence. Qed.
Lemma pairs_plus k h z : pairs k (pairs h z) = pairs (k+h) z.
Proof. induction k; cbn [pairs Nat.add]; congruence. Qed.
Lemma score_blocks p : count (blocks p)=p.
Proof. induction p; cbn [blocks]; [reflexivity|rewrite count0; cbn [count]; congruence]. Qed.
Lemma score_pairs p z : count (pairs p z)=p+count z.
Proof. induction p; cbn [pairs count Nat.add]; [reflexivity|rewrite count0; congruence]. Qed.
Lemma score_x p a z : score (xx p a z) = p+a+count z.
Proof. unfold xx. rewrite scoreL,count_ones,score_blocks,count0. lia. Qed.
Lemma score_c p a z : score (cc p a z) = p+a+count z.
Proof. unfold cc. rewrite scoreR,count_ones,score_blocks,count0. lia. Qed.
Lemma score_y p a z : score (yy p a z) = p+a+count z.
Proof. unfold yy. rewrite scoreR,count_ones,score_blocks. lia. Qed.

Lemma h10 l r : runs old 2 (CL (c0 (c1 l)) H r) (CL l H (c0 (c1 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma h00 l r : runs old 2 (CL (c0 (c0 l)) H r) (CR (c1 l) A (c1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma h1 l r : runs old 1 (CL (c1 l) H r) (CL l H (c1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma a1 l r : runs old 1 (CR l A (c1 r)) (CR (c1 l) A r).
Proof. destruct l,r; reflexivity. Qed.
Lemma a011 l r : runs old 5 (CR l A (c0 (c1 (c1 r)))) (CL l H (c1 (c0 (c1 r)))).
Proof. destruct l,r; reflexivity. Qed.
Lemma a010 l r : runs old 3 (CR l A (c0 (c1 (c0 r)))) (CL (c1 (c1 l)) D (c0 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma d1 l r : runs old 1 (CL (c1 l) D r) (CL l D (c1 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma d011 l r : runs old 3 (CL (c0 l) D (c1 (c1 r))) (CR (c0 (c1 (c0 l))) A r).
Proof. destruct l,r; reflexivity. Qed.
Lemma a00 l r : runs old 2 (CR l A (c0 (c0 r))) (CR (c1 (c1 l)) I r).
Proof. destruct l,r; reflexivity. Qed.
Lemma i11 l r : runs old 2 (CL (c1 (c1 l)) I r) (CL l I (c1 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma i01 l r : runs old 4 (CL (c1 (c0 l)) I r) (CL l H (c1 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma i01010 l r : runs old 9 (CR l I (c0 (c1 (c0 (c1 (c0 r)))))) (CL l H (c1 (c0 (c0 (c1 (c0 r)))))).
Proof. destruct l,r; reflexivity. Qed.
Lemma i0100 l r : runs old 4 (CR l I (c0 (c1 (c0 (c0 r))))) (CR (c1 (c0 (c0 (c1 l)))) Z r).
Proof. destruct l,r; reflexivity. Qed.
Lemma i00 l r : runs old 3 (CR l I (c0 (c0 r))) (CL l K (c1 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma k11 l r : runs old 8 (CL (c1 (c1 l)) K (c1 (c0 r))) (CL l K (c1 (c0 (c1 (c0 r))))).
Proof. destruct l,r; reflexivity. Qed.
Lemma k10 l r : runs old 2 (CL (c0 (c1 l)) K r) (CL l K (c1 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.
Lemma k00 l r : runs old 2 (CL (c0 (c0 l)) K r) (CL l H (c0 (c0 r))).
Proof. destruct l,r; reflexivity. Qed.

Lemma boot : runs old 261 (blank G) (xx 4 2 (pairs 3 nil)).
Proof. reflexivity. Qed.
Lemma link z : runs old 234 (yy 0 4 (pairs 2 z)) (xx 4 2 (pairs 3 (c0 (c0 z)))).
Proof. destruct z; reflexivity. Qed.
Lemma join4 r : runs old 5 (CL nil H (c0 (c0 r))) (yy 0 4 r).
Proof. destruct r; reflexivity. Qed.

Lemma rightA u l r : runs old u (CR l A (ones u r)) (CR (ones u l) A r).
Proof.
  revert l. induction u; intros l; [reflexivity|].
  via (a1 l (ones u r)). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma leftH u l r : runs old u (CL (ones u l) H r) (CL l H (ones u r)).
Proof.
  revert r. induction u; intros r; [reflexivity|].
  via (h1 (ones u l) r). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma leftD u l r : runs old u (CL (ones u l) D r) (CL l D (ones u r)).
Proof.
  revert r. induction u; intros r; [reflexivity|].
  via (d1 (ones u l) r). cbn [ones]. rewrite <- c1_comm. last (IHu _).
Qed.
Lemma cc_pair p a z : runs old (2*a+8) (cc p a (pairs 1 z)) (cc (S p) a z).
Proof.
  unfold cc. via (a010 (ones a (blocks p)) z).
  via (leftD (S (S a)) (blocks p) (c0 z)).
  cbn [ones]. rewrite <- (blocks0 p) at 1. via (d011 _ _).
  rewrite (blocks0 p). last (rightA a (blocks (S p)) (c0 z)). all:lia.
Qed.
Lemma cc_grow p a k z :
  runs old (k*(2*a+8)) (cc p a (pairs k z)) (cc (p+k) a z).
Proof.
  revert p. induction k as [|k IH]; intros p.
  - rewrite Nat.add_0_r. reflexivity.
  - via (cc_pair p a (pairs k z)). replace (p+S k) with (S p+k) by lia.
    last (IH (S p)). all:nia.
Qed.
Lemma cc_to_y p a k z :
  runs old (k*(2*a+8)+2) (cc p a (pairs k (c0 z))) (yy (p+k) (a+2) z).
Proof.
  via (cc_grow p a k (c0 z)). replace (a+2) with (S (S a)) by lia.
  last (a00 (ones a (blocks (p+k))) z).
Qed.
Lemma cc_to_x p a z :
  runs old (5+a) (cc p a (c1 (c1 z))) (xx p (S a) (c1 z)).
Proof.
  via (a011 (ones a (blocks p)) z).
  unfold xx. cbn [ones]. rewrite <- c1_comm. last (leftH a (blocks p) _).
Qed.
Print Assumptions boot.
Print Assumptions link.
Print Assumptions cc_to_y.
