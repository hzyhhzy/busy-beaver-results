From Wide Require Export Core.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => left true C
 | B,false => left true D | B,true => left true E
 | C,false => left true F | C,true => left false E
 | D,false => left false G | D,true => left false G
 | E,false => left false F | E,true => left false D
 | F,false => right true H | F,true => left false I
 | G,false => right true I | G,true => left false C
 | H,false => right true F | H,true => right true J
 | I,false => right false K | I,true => right false L
 | J,false => left true F | J,true => right true Z
 | K,false => right true K | K,true => right true L
 | L,false => right true A | L,true => left true G
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true C
 | B,false => left true D | B,true => left true E
 | C,false => right true F | C,true => left false E
 | D,false => left true J | D,true => left true G
 | E,false => left true I | E,true => left false G
 | F,false => right false H | F,true => right false A
 | G,false => left false I | G,true => left false J
 | H,false => right true H | H,true => right true A
 | I,false => right true K | I,true => left false F
 | J,false => left false C | J,true => left false C
 | K,false => right true I | K,true => right true L
 | L,false => left true I | L,true => right true Z
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => L | B => A | C => G | D => B | E => C | F => I | G => E | H => K | I => F | J => D | K => H | L => J | Mm => Mm | Nn => Nn | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
