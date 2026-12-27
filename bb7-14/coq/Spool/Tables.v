From Loom Require Export Steps.
From Shuttle Require Tables.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => right true C
 | B,false => left true D | B,true => left true B
 | C,false => left true E | C,true => right true F
 | D,false => right true G | D,true => left true H
 | E,false => left false I | E,true => left false E
 | F,false => right true Z | F,true => left true I
 | G,false => left true G | G,true => left true E
 | H,false => right true J | H,true => left false K
 | I,false => right true L | I,true => left false J
 | J,false => right false Mm | J,true => left true Nn
 | K,false => left false H | K,true => left false H
 | L,false => right true I | L,true => right true A
 | Mm,false => right true Mm | Mm,true => right true D
 | Nn,false => right true Mm | Nn,true => left true Nn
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
 | L,false => left true F | L,true => right true Nn
 | Mm,false => left true B | Mm,true => left true Mm
 | Nn,false => right true Z | Nn,true => left true G
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => Mm | B => D | C => H | D => K | E => G | F => E | G => I | H => J | I => Nn | J => L | K => A | L => C | Mm => B | Nn => F | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 82 (blank K) (X 4 0 (R (ones 6 nil))).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.

Definition price := Shuttle.Tables.price.
Definition seed := descent 2.
Definition before := Nat.iter 2 turn seed.
Definition count1 := (2*before+3)/3.
Definition middle := Nat.iter count1 turn seed.
Definition count2 := (2*middle+6)/3.
Definition final := Nat.iter count2 turn seed.
Definition points := 2*final+9.
Definition duration := 82 + (inner_time 2 + (spent turn price 2 seed +
    ((6*before+67) + (inner_time 2 + (spent turn price count1 seed +
     ((10*middle+91) + (inner_time 2 +
       (spent turn price count2 seed + (4*final+16))))))))).
