From Wiki Require Import First Second.
From Eleven Require Results.

Definition all_max a b c := Nat.max a (Nat.max b c).
Lemma combine a b c M :
 64+4*a<=M -> 64+4*b<=M -> 64+4*c<=M -> 64+4*all_max a b c<=M.
Proof. unfold all_max. lia. Qed.

Local Opaque Fww FwN total result target next omega plus twice.
Theorem twelve_wiki : exists t u v s x y,
  achieves reference t s /\ achieves stack13 u x /\ achieves delay14 v y /\
  achieves surgeRN (total 0) (result 0) /\ achieves surgeN (total 1) (result 1) /\
  s<=t /\ x<=u /\ y<=v /\
  64+4*all_max t u v<result 0 /\
  plus (target-1) (64+4*all_max t u v)<result 0 /\
  twice target<result 0 /\
  4*twice (next (omega 7))<result 1 /\
  result 0<result 1 /\ result 0<total 0 /\ result 1<total 1 /\ total 0<total 1.
Proof.
 destruct stronger_base as [a [b [E [A H]]]].
 destruct stack13_bound as [c [d [F [B [I J]]]]].
 destruct delay14_bound as [e [f' [G [C [K L]]]]].
 destruct (versus _ (combine _ _ _ _ H (Nat.le_trans _ _ _ I J) (Nat.le_trans _ _ _ K L))) as [U V].
 exists a,c,e,b,d,f'.
 split;[exact E|]. split;[exact F|]. split;[exact G|].
 split;[exact surge_right|]. split;[exact surge_left|].
 split;[exact A|]. split;[exact B|]. split;[exact C|].
 split;[exact U|]. split;[exact V|].
 split;[exact beyond_right|]. split;[exact beyond_left|].
 split;[exact (proj1 surge_stronger)|]. split;[exact (size 0)|].
 split;[exact (size 1)|exact (proj2 surge_stronger)].
Qed.

(* The full statements are printed separately. Each uses the same small-f scale. *)
Definition XI : Prop := ltac:(let T := type of eleven_wiki in exact T).
Definition XII : Prop := ltac:(let T := type of twelve_wiki in exact T).
Theorem champions : XI /\ XII.
Proof. exact (conj eleven_wiki twelve_wiki). Qed.
Check eleven_wiki.
Check twelve_wiki.
Check champions.
Print Assumptions twelve_wiki.
Print Assumptions champions.
