From Higher Require Import Core.
From Cord Require Export Switch.

Definition ready n z:=X (2*(n+1)) 0 (V (R z)).
Definition stop n:=CR (c1 (c0 (ones 4 (ones (2*n) nil)))) Z (U nil).
Lemma triple n z : runs body 8 (gate n (zeros 3 z)) (ready n z).
Proof.
 unfold ready. replace (2*(n+1)) with (S(S(2*n))) by lia.
 destruct z;reflexivity.
Qed.
Lemma normal n z : runs body (4*n+15) (X 0 n (R (zeros 3 z))) (ready n z).
Proof. via (gate_r n _). last (triple n z). all:lia. Qed.
Lemma halt n : runs body (4*n+10) (X 0 n (R (R (U nil)))) (stop n).
Proof.
 via (gate_r n _).
 assert (a:runs body 3 (gate n (R (U nil))) (stop n)) by reflexivity. last a. all:lia.
Qed.
Lemma score_of n : score (stop n)=2*n+6.
Proof.
 unfold stop. rewrite scoreR. change (1+count (c0 (ones 4 (ones (2*n) nil)))+1=2*n+6).
 rewrite count0,!count_ones. cbn [count]. lia.
Qed.

Lemma escan n l r : runs body (2*n) (CL (ones (2*n) l) E r) (CL l E (zeros (2*n) r)).
Proof.
  revert r. induction n as [|n IH];intro r; [reflexivity|].
  replace (2*S n) with (S (S (2*n))) by lia.
  assert (e:runs body 2 (CL (c1 (c1 (ones (2*n) l))) E r)
                         (CL (ones (2*n) l) E (c0 (c0 r)))).
  { reflexivity. }
  via e. cbn [zeros]. rewrite <-c0_comm, <-c0_comm. last (IH _). all:lia.
Qed.
Lemma out k z : runs body 7 (CL nil E (zeros (S k) z)) (gate 0 (zeros k z)).
Proof. cbn [zeros]. destruct (zeros k z);reflexivity. Qed.
Lemma restore n z : runs body (2*n+19)
  (CL (ones (2*(n+2)) nil) E z) (ready 0 (zeros (2*n) z)).
Proof.
 via (escan (n+2) nil z). replace (2*(n+2)) with (S(3+2*n)) by lia.
 via (out (3+2*n) z). rewrite <-zeros_cat.
 last (triple 0 _). all:lia.
Qed.
Lemma ten n z : runs body (2*n+23) (gate n (U (c0 z))) (ready 0 (zeros (2*n) (ones 2 z))).
Proof.
 assert (a:runs body 4 (gate n (U (c0 z))) (CL (ones (2*(n+2)) nil) E (ones 2 z))).
 { replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia. destruct z;reflexivity. }
 via a. last (restore n _). all:lia.
Qed.
Lemma eleven n z : runs body (2*n+25) (gate n (ones 2 z)) (ready 0 (zeros (2*n+1) (U z))).
Proof.
 assert (a:runs body 6 (gate n (ones 2 z)) (CL (ones (2*(n+2)) nil) E (c0 (U z)))).
 { replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia. destruct z;reflexivity. }
 via a. rewrite <-zeros_cat. last (restore n _). all:lia.
Qed.

Lemma scan_out n z : runs body (2*(n+3)+1)
 (CL nil J (zeros (2*(n+3)) (ones 2 z))) (gate (n+2) (U z)).
Proof.
 assert (a:runs body (2*(n+3)) (CL nil J (zeros (2*(n+3)) (ones 2 z)))
                        (CR (ones (2*(n+3)) nil) J (c0 (ones 2 z)))).
 { pose proof (scan (n+3) nil (c0 (ones 2 z))) as h.
   rewrite c0_comm in h. unfold CR in h. rewrite top0,pop0 in h. exact h. }
 via a.
 assert (e:runs body 1 (CR (ones (2*(n+3)) nil) J (c0 (ones 2 z))) (gate (n+2) (U z))).
 { replace (2*(n+3)) with (S(S(2*(n+2)))) by lia. reflexivity. }
 last e. all:lia.
Qed.
Lemma extend n z : runs body (4*n+20) (gate n (V (U z))) (gate (n+2) (U z)).
Proof.
 assert (a:runs body 8 (gate n (V (U z))) (CL (ones (2*(n+2)) nil) H (c0 (ones 2 z)))).
 { replace (2*(n+2)) with (S(S(S(S(2*n))))) by lia. destruct z;reflexivity. }
 via a. via (cscan (n+2) nil _). rewrite c0_comm.
 assert (a1:runs body 1 (CL nil H (c0 (zeros (2*(n+2)) (ones 2 z))))
                            (CL nil J (zeros (2*(n+3)) (ones 2 z)))).
 { replace (2*(n+3)) with (S(S(2*(n+2)))) by lia.
   cbn [zeros]. destruct (zeros (2*(n+2)) (ones 2 z));reflexivity. }
 via a1. last (scan_out n z). all:lia.
Qed.
Print Assumptions normal.
Print Assumptions halt.
Print Assumptions ten.
Print Assumptions eleven.
Print Assumptions extend.
