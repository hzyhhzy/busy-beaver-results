From Loom Require Export Steps.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => left true A
 | B,false => right true C | B,true => left false D
 | C,false => right true B | C,true => right true E
 | D,false => right false F | D,true => left true G
 | E,false => left true A | E,true => right true H
 | F,false => right true F | F,true => right true I
 | G,false => right true F | G,true => left true G
 | H,false => left true A | H,true => right true J
 | I,false => right true K | I,true => left true L
 | J,false => right true Z | J,true => left true B
 | K,false => left true K | K,true => left true Mm
 | L,false => right true D | L,true => left false Nn
 | Mm,false => left false B | Mm,true => left false Mm
 | Nn,false => left false L | Nn,true => left false L
  | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true A | A,true => right true B
 | B,false => right true E | B,true => left true C
 | C,false => right true H | C,true => left false D
 | D,false => left false C | D,true => left false C
 | E,false => left true E | E,true => left true F
 | F,false => left false G | F,true => left false F
 | G,false => right true J | G,true => left false H
 | H,false => right false A | H,true => left true I
 | I,false => right true A | I,true => left true I
 | J,false => right true G | J,true => right true K
 | K,false => left true Mm | K,true => right true L
 | L,false => left true Mm | L,true => right true Nn
 | Mm,false => left true G | Mm,true => left true Mm
 | Nn,false => right true Z | Nn,true => left true G
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => F | B => I | C => L | D => Nn | E => K | F => Mm | G => B | H => D | I => G | J => C | K => E | L => H | Mm => A | Nn => J | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 31 (blank Mm) (X 2 0 (R nil)).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.

Definition price n := 20*n+67+inner_time (n+3).
Definition count2 := (2*value13+3)/3.
Definition final := Nat.iter count2 turn seed13.
Definition points := 2*final+9.
Definition duration := 31 + (inner_time 1 + ((6*seed13+45) +
    (inner_time 1 + (spent turn price turns13 seed13 +
     ((6*value13+47) + (inner_time 1 + (spent turn price count2 seed13 + (4*final+16)))))))).
