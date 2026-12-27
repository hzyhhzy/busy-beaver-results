From Twelve Require Export Compare.
From Shuttle Require Export Paths.
From Loom Require Export Parity.

(* Both K on empty input and L on empty input start the same return
   sweep. A single bit before the empty tail adds one more 1 to the
   entire second batch. *)
Lemma prepare k : runs body (k+27) (CL (ones (S(S k)) nil) Mm (c1 nil))
                                     (X 2 0 (R (ones k nil))).
Proof.
 via (backscan (S(S k)) (c1 nil)). rewrite c1_comm.
 assert (b:runs body 11 (CL nil Mm (c1 (ones (S(S k)) nil)))
                       (X 0 0 (ones 2 (R (ones k nil))))) by reflexivity.
 via b. last (Shuttle.Motion.incs0 2 0 (R (ones k nil))). all:unfold ut;lia.
Qed.
Lemma reload n : runs body (6*n+45) (X 0 n (R nil)) (X 2 0 (R (ones (2*n+4) nil))).
Proof.
 via (fork n nil).
 assert (a:runs body 1 (CR (ones (2*n+6) nil) K nil)
                       (CL (ones (2*n+6) nil) Mm (c1 nil))) by reflexivity.
 via a. replace (2*n+6) with (S(S(2*n+4))) by lia.
 last (prepare (2*n+4)). all:lia.
Qed.
Lemma second n : runs body (6*n+47) (X 0 n (R (U nil))) (X 2 0 (R (ones (2*n+5) nil))).
Proof.
 via (fork n (U nil)).
 assert (a:runs body 2 (CR (ones (2*n+6) nil) K (U nil))
                       (CL (ones (S(2*n+6)) nil) Mm (c1 nil))) by reflexivity.
 via a. replace (2*n+6) with (S(2*n+5)) by lia.
 last (prepare (2*n+5)). all:lia.
Qed.
Definition stop n := CR (ones (2*n+9) nil) Z nil.
Lemma end_here n : runs body (4*n+16) (X 0 n (R (U (U nil)))) (stop n).
Proof.
 via (fork n (U (U nil))).
 unfold stop. replace (2*n+9) with (S(S(S(2*n+6)))) by lia.
 assert (e:runs body 3 (CR (ones (2*n+6) nil) K (U (U nil)))
                        (CR (ones (S(S(S(2*n+6)))) nil) Z nil)) by reflexivity.
 last e. all:lia.
Qed.

Lemma sequential k n : block n -> block (Nat.iter k turn n).
Proof. intro h. induction k;[exact h|apply whole]. Qed.
Lemma multiple : block value13.
Proof. exact (sequential turns13 seed13 (whole 1)). Qed.
Local Opaque turn turns13 seed13 inner_time value13.
Lemma size2 : 2*value13+5=3*count2+2.
Proof.
 destruct multiple as [b e].
 pose proof (proj1 (residue value13 b e)). unfold count2. lia.
Qed.
Local Transparent seed13 value13.
Lemma to_seed z : runs body (inner_time 1) (X 2 0 (R z)) (X 0 seed13 (R z)).
Proof. unfold seed13. exact (arrive 1 z). Qed.
Local Opaque turn turns13 count2 seed13 inner_time.
Lemma first_batch : runs body (spent turn price turns13 seed13)
   (X 0 seed13 (R (ones (2*seed13+4) nil)))
   (X 0 value13 (R (U nil))).
Proof. rewrite size13,<-ones_cat. exact (cycles turns13 seed13 (U nil)). Qed.
Local Opaque value13.
Lemma second_batch : runs body (spent turn price count2 seed13)
   (X 0 seed13 (R (ones (2*value13+5) nil)))
   (X 0 final (R (U(U nil)))).
Proof. rewrite size2,<-ones_cat. exact (cycles count2 seed13 (U(U nil))). Qed.
Local Opaque final.
Definition tail_run :=
  cat (to_seed nil) (cat (reload seed13)
    (cat (to_seed (ones (2*seed13+4) nil)) (cat first_batch
       (cat (second value13) (cat (to_seed (ones (2*value13+5) nil))
         (cat second_batch (end_here final))))))).
Lemma complete : runs body duration (blank Mm) (stop final).
Proof. exact (cat entry tail_run). Qed.
Lemma score_of n : score (stop n) = 2*n+9.
Proof. unfold stop. rewrite scoreR,count_ones. cbn [count]. lia. Qed.
Local Opaque duration.
Theorem blank14 : achieves standard duration points.
Proof.
 exists (translate rename false (stop final)).
 split;[exact (trans_run iso complete)|]. split;[reflexivity|].
 rewrite trans_score. exact (score_of _).
Qed.
Local Transparent duration.
Lemma margin : points+26<=duration.
Proof.
 pose proof (time_score tail_run) as H.
 rewrite score_of in H.
 change (2*final+9 <= 5+(inner_time 1 + ((6*seed13+45) +
    (inner_time 1 + (spent turn price turns13 seed13 +
     ((6*value13+47) + (inner_time 1 + (spent turn price count2 seed13 + (4*final+16))))))))) in H.
 unfold points,duration. lia.
Qed.
Print Assumptions reload.
Print Assumptions second.
Print Assumptions size2.
Print Assumptions blank14.
Print Assumptions margin.
