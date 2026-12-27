From Eleven Require Export Tables.
From Higher Require Import Core.

(* u=1, v=00, r=01.  n is half the actual width. *)
Definition X p n z := CR (ones (2*n) (c0 (ones p nil))) A z.
Definition final n := CR (ones (2*n+4) nil) Z nil.
Lemma weight_final n : score (final n) = 2*n+4.
Proof. unfold final. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Lemma vs_fold n z : vs n z = zeros (2*n) z.
Proof. reflexivity. Qed.
Lemma prefix k l : c1 (ones k l) = ones (S k) l.
Proof. reflexivity. Qed.

Section Local.
Variable h:bool.
Local Notation t := (raw h).
Lemma init : runs t 41 (blank B) (X 8 0 (R nil)).
Proof. destruct h;reflexivity. Qed.
Lemma au l r : runs t 1 (CR l A (c1 r)) (CL l D (c1 r)).
Proof. destruct h,l;reflexivity. Qed.
Lemma av l r : runs t 3 (CR l A (V r)) (CL l C (c1 (c1 r))).
Proof. destruct h,l,r;reflexivity. Qed.
Lemma ar l r : runs t 3 (CR l A (R r)) (CL l C (c0 (c1 r))).
Proof. destruct h,l,r;reflexivity. Qed.
Lemma cscan k l r : runs t k (CL (ones k l) C r) (CL l C (zeros k r)).
Proof.
  revert r. induction k as [|k IH]; intro r; [reflexivity|].
  assert (e:runs t 1 (CL (ones (S k) l) C r) (CL (ones k l) C (c0 r))).
  { cbn [ones]. destruct h; reflexivity. }
  via e. cbn [zeros]. rewrite <-c0_comm. last (IH _).
Qed.
Lemma cend l r : runs t 1 (CL (c0 l) C r) (CL l E (c0 r)).
Proof. destruct h,l,r; reflexivity. Qed.
Lemma dscan n l r : runs t (2*n) (CL (ones (2*n) l) D r) (CL l D (zeros (2*n) r)).
Proof.
  revert r. induction n as [|n IH];intro r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  assert (e:runs t 2 (CL (c1 (c1 (ones (2*n) l))) D r)
                         (CL (ones (2*n) l) D (c0 (c0 r)))).
  { destruct h;reflexivity. }
  via e. cbn [zeros]. rewrite <-c0_comm, <-c0_comm. last (IH _). all:lia.
Qed.
Lemma gscan k l z : runs t (k+1) (CR l G (zeros k (c1 z)))
                                  (CR (ones (S k) l) A z).
Proof.
  revert l. induction k as [|k IH];intro l; [destruct h;reflexivity|].
  assert (e:runs t 1 (CR l G (zeros (S k) (c1 z))) (CR (c1 l) G (zeros k (c1 z)))).
  { cbn [zeros]. destruct h;unfold CR; rewrite top0,pop0;reflexivity. }
  via e. specialize (IH (c1 l)). rewrite c1_comm in IH. last IH.
Qed.
Lemma dturn k l z : runs t (k+2) (CL (c0 l) D (zeros k (c1 z)))
                                  (CR (ones k (c0 (c1 l))) A z).
Proof.
  destruct k as [|k].
  - destruct h,l;reflexivity.
  - assert (e:runs t 2 (CL (c0 l) D (zeros (S k) (c1 z)))
                  (CR (c0 (c1 l)) G (zeros k (c1 z)))).
    { cbn [zeros]. destruct h,l,(zeros k (c1 z));reflexivity. }
    via e. last (gscan k _ _). all:lia.
Qed.
Lemma raise p n z : runs t (4*n+3) (X p n (U z)) (X (S p) n z).
Proof.
  unfold X,U. via (au _ z). via (dscan n _ _). last (dturn (2*n) _ _). all:lia.
Qed.
Lemma after_v p n z : runs t (2*n+4) (X p n (V z))
   (CL (ones p nil) E (zeros (2*n+1) (c1 (c1 z)))).
Proof.
  unfold X. via (av _ _). via (cscan (2*n) _ _).
  replace (2*n+1) with (S (2*n)) by lia. last (cend _ _). all:lia.
Qed.
Lemma after_r p n z : runs t (2*n+4) (X p n (R z))
   (CL (ones p nil) E (zeros (2*n+2) (c1 z))).
Proof.
  unfold X. via (ar _ _). via (cscan (2*n) _ _).
  replace (2*n+2) with (S (S (2*n))) by lia. cbn [zeros].
  rewrite (c0_comm (2*n)). last (cend _ _). all:lia.
Qed.
End Local.
Print Assumptions init.
Print Assumptions after_r.
