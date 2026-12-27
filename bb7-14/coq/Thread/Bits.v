From Thread Require Export Tables.
From Higher Require Import Core.

(* u=1, v=00, r=01.  n is half the actual width. *)
Definition X p n z := CR (ones (2*n) (c0 (ones p nil))) A z.
Lemma vs_fold n z : vs n z = zeros (2*n) z.
Proof. reflexivity. Qed.
Lemma prefix k l : c1 (ones k l) = ones (S k) l.
Proof. reflexivity. Qed.

Definition even n:=exists k,n=2*k.
Lemma e_zero : even 0. Proof. exists 0. reflexivity. Qed.
Section Local.
Local Notation t := body.
Lemma init : runs t 142 (blank B) (X 6 0 (R (zeros 6 (U nil)))).
Proof. reflexivity. Qed.
Lemma au l r : runs t 1 (CR l A (c1 r)) (CL l C (c1 r)).
Proof. destruct l;reflexivity. Qed.
Lemma av l r : runs t 3 (CR l A (V r)) (CL l G (c1 (c1 r))).
Proof. destruct l,r;reflexivity. Qed.
Lemma ar l r : runs t 3 (CR l A (R r)) (CL l G (c0 (c1 r))).
Proof. destruct l,r;reflexivity. Qed.
Lemma scan4 q (ok:q=C \/ q=G) k l r :
 runs t (4*k) (CL (ones (4*k) l) q r) (CL l q (zeros (4*k) r)).
Proof.
 revert r. induction k as [|k IH];intro r; [reflexivity|].
 replace (4*S k) with (S(S(S(S(4*k))))) by lia.
 assert (a:runs t 4 (CL (ones (S(S(S(S(4*k))))) l) q r)
                       (CL (ones (4*k) l) q (c0(c0(c0(c0 r)))))).
 { destruct ok as [e|e];subst q;reflexivity. }
 via a. cbn [zeros]. rewrite <- !c0_comm. last (IH _). all:lia.
Qed.
Lemma dscan n q (ok:q=C \/ q=G) l r : even n ->
 runs t (2*n) (CL (ones (2*n) l) q r) (CL l q (zeros (2*n) r)).
Proof. intros [k e]. replace (2*n) with (4*k) by lia. exact (scan4 _ ok _ _ _). Qed.
Lemma cend l r : runs t 1 (CL (c0 l) G r) (CL l I (c0 r)).
Proof. destruct l,r; reflexivity. Qed.
Lemma gscan k l z : runs t (k+1) (CR l H (zeros k (c1 z)))
                                  (CR (ones (S k) l) A z).
Proof.
  revert l. induction k as [|k IH];intro l; [reflexivity|].
  assert (e:runs t 1 (CR l H (zeros (S k) (c1 z))) (CR (c1 l) H (zeros k (c1 z)))).
  { cbn [zeros]. unfold CR; rewrite top0,pop0;reflexivity. }
  via e. specialize (IH (c1 l)). rewrite c1_comm in IH. last IH.
Qed.
Lemma dturn k l z : runs t (k+2) (CL (c0 l) C (zeros k (c1 z)))
                                  (CR (ones k (c0 (c1 l))) A z).
Proof.
  destruct k as [|k].
  - destruct l;reflexivity.
  - assert (e:runs t 2 (CL (c0 l) C (zeros (S k) (c1 z)))
                  (CR (c0 (c1 l)) H (zeros k (c1 z)))).
    { cbn [zeros]. destruct l,(zeros k (c1 z));reflexivity. }
    via e. last (gscan k _ _). all:lia.
Qed.
Lemma raise p n z : even n -> runs t (4*n+3) (X p n (U z)) (X (S p) n z).
Proof.
  intro h. unfold X,U. via (au _ z). via (dscan n C (or_introl eq_refl) _ _ h). last (dturn (2*n) _ _). all:lia.
Qed.
Lemma after_v p n z : even n -> runs t (2*n+4) (X p n (V z))
   (CL (ones p nil) I (zeros (2*n+1) (c1 (c1 z)))).
Proof.
  intro h. unfold X. via (av _ _). via (dscan n G (or_intror eq_refl) _ _ h).
  replace (2*n+1) with (S (2*n)) by lia. last (cend _ _). all:lia.
Qed.
Lemma after_r p n z : even n -> runs t (2*n+4) (X p n (R z))
   (CL (ones p nil) I (zeros (2*n+2) (c1 z))).
Proof.
  intro h. unfold X. via (ar _ _). via (dscan n G (or_intror eq_refl) _ _ h).
  replace (2*n+2) with (S (S (2*n))) by lia. cbn [zeros].
  rewrite (c0_comm (2*n)). last (cend _ _). all:lia.
Qed.
End Local.
Print Assumptions init.
Print Assumptions after_r.
