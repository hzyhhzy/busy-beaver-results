From Cord Require Export Tables.
From Higher Require Import Core.

(* u=1, v=00, r=01.  n is half the actual width. *)
Definition X p n z := CR (ones (2*n) (c0 (ones p nil))) A z.
Lemma vs_fold n z : vs n z = zeros (2*n) z.
Proof. reflexivity. Qed.
Lemma prefix k l : c1 (ones k l) = ones (S k) l.
Proof. reflexivity. Qed.

Section Local.
Local Notation t := body.
Lemma init : runs t 34 (blank D) (X 2 0 (V (R (ones 2 nil)))).
Proof. reflexivity. Qed.
Lemma au l r : runs t 1 (CR l A (c1 r)) (CL l C (c1 r)).
Proof. destruct l;reflexivity. Qed.
Lemma av l r : runs t 3 (CR l A (V r)) (CL l H (c1 (c1 r))).
Proof. destruct l,r;reflexivity. Qed.
Lemma ar l r : runs t 3 (CR l A (R r)) (CL l H (c0 (c1 r))).
Proof. destruct l,r;reflexivity. Qed.
Lemma cscan n l r : runs t (2*n) (CL (ones (2*n) l) H r) (CL l H (zeros (2*n) r)).
Proof.
  revert r. induction n as [|n IH];intro r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  assert (e:runs t 2 (CL (c1 (c1 (ones (2*n) l))) H r)
                         (CL (ones (2*n) l) H (c0 (c0 r)))).
  { reflexivity. }
  via e. cbn [zeros]. rewrite <-c0_comm, <-c0_comm. last (IH _). all:lia.
Qed.
Lemma cend l r : runs t 1 (CL (c0 l) H r) (CL l J (c0 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma dscan n l r : runs t (2*n) (CL (ones (2*n) l) C r) (CL l C (zeros (2*n) r)).
Proof.
  revert r. induction n as [|n IH];intro r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  assert (e:runs t 2 (CL (c1 (c1 (ones (2*n) l))) C r)
                         (CL (ones (2*n) l) C (c0 (c0 r)))).
  { reflexivity. }
  via e. cbn [zeros]. rewrite <-c0_comm, <-c0_comm. last (IH _). all:lia.
Qed.
Lemma gscan k l z : runs t (k+1) (CR l I (zeros k (c1 z)))
                                  (CR (ones (S k) l) A z).
Proof.
  revert l. induction k as [|k IH];intro l; [reflexivity|].
  assert (e:runs t 1 (CR l I (zeros (S k) (c1 z))) (CR (c1 l) I (zeros k (c1 z)))).
  { cbn [zeros]. unfold CR; rewrite top0,pop0;reflexivity. }
  via e. specialize (IH (c1 l)). rewrite c1_comm in IH. last IH.
Qed.
Lemma dturn k l z : runs t (k+2) (CL (c0 l) C (zeros k (c1 z)))
                                  (CR (ones k (c0 (c1 l))) A z).
Proof.
  destruct k as [|k].
  - destruct l;reflexivity.
  - assert (e:runs t 2 (CL (c0 l) C (zeros (S k) (c1 z)))
                  (CR (c0 (c1 l)) I (zeros k (c1 z)))).
    { cbn [zeros]. destruct l,(zeros k (c1 z));reflexivity. }
    via e. last (gscan k _ _). all:lia.
Qed.
Lemma raise p n z : runs t (4*n+3) (X p n (U z)) (X (S p) n z).
Proof.
  unfold X,U. via (au _ z). via (dscan n _ _). last (dturn (2*n) _ _). all:lia.
Qed.
Lemma after_v p n z : runs t (2*n+4) (X p n (V z))
   (CL (ones p nil) J (zeros (2*n+1) (c1 (c1 z)))).
Proof.
  unfold X. via (av _ _). via (cscan n _ _).
  replace (2*n+1) with (S (2*n)) by lia. last (cend _ _). all:lia.
Qed.
Lemma after_r p n z : runs t (2*n+4) (X p n (R z))
   (CL (ones p nil) J (zeros (2*n+2) (c1 z))).
Proof.
  unfold X. via (ar _ _). via (cscan n _ _).
  replace (2*n+2) with (S (S (2*n))) by lia. cbn [zeros].
  rewrite (c0_comm (2*n)). last (cend _ _). all:lia.
Qed.
End Local.
Print Assumptions init.
Print Assumptions after_r.
