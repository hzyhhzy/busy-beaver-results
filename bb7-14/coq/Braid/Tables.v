From Wide Require Export Core.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => right true Z
 | B,false => left true C | B,true => left false B
 | C,false => right true D | C,true => left true E
 | D,false => left true D | D,true => left true F
 | E,false => right true G | E,true => left false H
 | F,false => left false I | F,true => left false F
 | G,false => right false J | G,true => right false C
 | H,false => left false E | H,true => left false E
 | I,false => right true K | I,true => left false G
 | J,false => right true J | J,true => right true C
 | K,false => right true I | K,true => right false L
 | L,false => right true Mm | L,true => left false A
 | Mm,false => right true F | Mm,true => right true L
  | Nn,_ | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true C
 | B,false => left true B | B,true => left true D
 | C,false => right true E | C,true => left false F
 | D,false => left false G | D,true => left false D
 | E,false => right false H | E,true => right false A
 | F,false => left false C | F,true => left false C
 | G,false => right true I | G,true => left false E
 | H,false => right true H | H,true => right true A
 | I,false => right true G | I,true => right false J
 | J,false => right true Mm | J,true => left false K
 | K,false => left true L | K,true => right true Z
 | L,false => left true A | L,true => left false L
 | Mm,false => right true D | Mm,true => right true J
  | Nn,_ | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => C | B => D | C => E | D => F | E => G | F => H | G => I | H => J | I => K | J => L | K => A | L => B | Mm => Mm | Nn => Nn | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
