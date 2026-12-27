From Wide Require Export Core.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => right false C
 | B,false => left true A | B,true => right true A
 | C,false => right false D | C,true => right true E
 | D,false => left true F | D,true => right true G
 | E,false => left true E | E,true => left false B
 | F,false => right true F | F,true => right true H
 | G,false => left true I | G,true => right false J
 | H,false => right false K | H,true => right false H
 | I,false => left false L | I,true => left false D
 | J,false => right false G | J,true => right false G
 | K,false => left true Mm | K,true => right false I
 | L,false => left true L | L,true => left true D
 | Mm,false => left true Mm | Mm,true => left true Nn
 | Nn,false => right true Z | Nn,true => right true K
  | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true D
 | B,false => left true B | B,true => left true C
 | C,false => left false E | C,true => left false C
 | D,false => right true F | D,true => left false H
 | E,false => right true J | E,true => left false F
 | F,false => right false G | F,true => right false A
 | G,false => right true G | G,true => right true A
 | H,false => left false D | H,true => left false D
 | I,false => left true L | I,true => left false Mm
 | J,false => right true J | J,true => right true K
 | K,false => left true Z | K,true => left true E
 | L,false => right true I | L,true => left true I
 | Mm,false => left false A | Mm,true => left true Nn
 | Nn,false => right true Nn | Nn,true => right false L
  | Z,_ => right false Z
  end.

Definition rename q := match q with
  | A => D | B => F | C => H | D => G | E => K | F => I | G => L | H => J | I => A | J => Mm | K => Nn | L => B | Mm => C | Nn => E | Z => Z end.
Lemma iso : isocode body standard rename true.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Print Assumptions iso.
