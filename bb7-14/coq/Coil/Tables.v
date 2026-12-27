From Loom Require Export Steps.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => right false C
 | B,false => right true D | B,true => left false E
 | C,false => right true Z | C,true => right false B
 | D,false => left true D | D,true => left true F
 | E,false => left false G | E,true => left true E
 | F,false => left false H | F,true => left false F
 | G,false => right true I | G,true => right true A
 | H,false => left false G | H,true => left false J
 | I,false => right true G | I,true => left true H
 | J,false => right true K | J,true => left true J
 | K,false => right true K | K,true => right true L
 | L,false => right true D | L,true => left true Mm
 | Mm,false => right true Nn | Mm,true => left false Nn
 | Nn,false => right false K | Nn,true => left false Mm
  | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true A | A,true => right true B
 | B,false => right true E | B,true => left true C
 | C,false => right true D | C,true => left false D
 | D,false => right false A | D,true => left false C
 | E,false => left true E | E,true => left true F
 | F,false => left false G | F,true => left false F
 | G,false => left false I | G,true => left false H
 | H,false => right true A | H,true => left true H
 | I,false => right true J | I,true => right true K
 | J,false => right true I | J,true => left true G
 | K,false => left true L | K,true => right false Nn
 | L,false => right true E | L,true => left false Mm
 | Mm,false => left false I | Mm,true => left true Mm
 | Nn,false => right true Z | Nn,true => right false L
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => K | B => L | C => Mm | D => Nn | E => D | F => F | G => H | H => J | I => G | J => I | K => A | L => B | Mm => E | Nn => C | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 86 (blank K) (X 4 0 (R (U (U (R nil))))).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.

Definition add3 n:=n+3.
Definition one_fee n:=8*n+31.
Definition diag3 n:=down add2 add3 (S n) 0.
Definition base_fee n:=20*n+41+tails 1 add2 ot one_fee (S n) 0.
Definition descend k:=down diag3 idle k 0.
Definition scan k:=tails 0 diag3 base_fee (fun _=>0) k 0.
Definition phase n:=descend (n+4).
Definition fee n:=20*n+90+scan (n+4).
Definition seed := descend 2.
Definition count1 := (seed-1)/2.
Definition first := Nat.iter count1 phase seed.
Definition count2 := (first+3)/2.
Definition second := Nat.iter count2 phase seed.
Definition count3 := (second-1)/2.
Definition final := Nat.iter count3 phase seed.
Definition points := 2*final+14.
Definition duration := 86 + (scan 2 + ((6*seed+78) +
    (scan 2 + (spent phase fee count1 seed +
    ((6*first+84) + (scan 2 + (spent phase fee count2 seed +
     ((6*second+70) + (scan 2 +
       (spent phase fee count3 seed + (4*final+26))))))))))).
