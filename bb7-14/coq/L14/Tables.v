From Loom Require Export Steps.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true C
 | B,false => left true B | B,true => left true D
 | C,false => right true E | C,true => left false F
 | D,false => left false G | D,true => left false G
 | E,false => right false H | E,true => left true I
 | F,false => left false C | F,true => left false C
 | G,false => left false J | G,true => left false G
 | H,false => right true H | H,true => right true A
 | I,false => right true H | I,true => left true I
 | J,false => right true K | J,true => left false E
 | K,false => right true J | K,true => right true L
 | L,false => right true Z | L,true => right true Mm
 | Mm,false => left false Nn | Mm,true => left false E
 | Nn,false => left true K | Nn,true => left true Nn
  | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true A | A,true => right true B
 | B,false => right true E | B,true => left true C
 | C,false => right true H | C,true => left false D
 | D,false => left false C | D,true => left false C
 | E,false => left true E | E,true => left true Nn
 | F,false => left false G | F,true => left false F
 | G,false => right true J | G,true => left false H
 | H,false => right false A | H,true => left true I
 | I,false => right true A | I,true => left true I
 | J,false => right true G | J,true => right true K
 | K,false => right true Z | K,true => right true L
 | L,false => left false Mm | L,true => left false H
 | Mm,false => left true J | Mm,true => left true Mm
 | Nn,false => left false F | Nn,true => left false F
  | Z,_ => right false Z
  end.

Definition rename q := match q with
  | A => H | B => A | C => C | D => F | E => B | F => G | G => J | H => E | I => I | J => K | K => L | L => Mm | Mm => Nn | Nn => D | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 86 (blank B) (X 6 0 (R (U nil))).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.
