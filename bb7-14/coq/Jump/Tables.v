From Loom Require Export Steps.
From Shuttle Require Tables.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => right true C
 | B,false => left true D | B,true => left true B
 | C,false => left false E | C,true => left true D
 | D,false => right true F | D,true => left false G
 | E,false => right true Z | E,true => right true A
 | F,false => right true D | F,true => right true E
 | G,false => right false H | G,true => left true I
 | H,false => right true H | H,true => right true J
 | I,false => right true H | I,true => left true I
 | J,false => right true K | J,true => left true L
 | K,false => left true K | K,true => left true Mm
 | L,false => right true G | L,true => left false Nn
 | Mm,false => left false D | Mm,true => left false Mm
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
 | K,false => right true Z | K,true => right true L
 | L,false => left true Mm | L,true => right true Nn
 | Mm,false => left true G | Mm,true => left true Mm
 | Nn,false => left false K | Nn,true => left true G
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => H | B => J | C => L | D => Nn | E => K | F => Mm | G => D | H => G | I => I | J => F | K => E | L => A | Mm => B | Nn => C | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 34 (blank L) (X 2 0 (R (U nil))).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.

Definition price := Shuttle.Tables.price.
Definition count2 := Shuttle.Tables.count2.
Definition final := Shuttle.Tables.final.
Definition points := 2*turn final+7.
Definition duration := 34 + (inner_time 1 + ((6*seed13+47) +
    (inner_time 1 + (spent turn price turns13 seed13 +
     ((6*value13+51) + (inner_time 1 +
       (spent turn price count2 seed13 + (price final+(4*turn final+14))))))))).
