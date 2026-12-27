From Wide Require Export Core.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => left false C
 | B,false => right true D | B,true => left true E
 | C,false => right false F | C,true => right false C
 | D,false => left true D | D,true => left true G
 | E,false => right true H | E,true => left false I
 | F,false => right true Z | F,true => right true A
 | G,false => left false J | G,true => left false G
 | H,false => right false K | H,true => right false B
 | I,false => left false E | I,true => left false E
 | J,false => right true L | J,true => left false H
 | K,false => right true K | K,true => right true B
 | L,false => right true J | L,true => left true A
  | Mm,_ | Nn,_ | Z,_ => right false Z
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
 | I,false => right true G | I,true => left true J
 | J,false => left true A | J,true => left false K
 | K,false => right false L | K,true => right false K
 | L,false => right true Z | L,true => right true J
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => B | B => D | C => E | D => G | E => H | F => I | G => J | H => K | I => L | J => A | K => C | L => F | Mm => Mm | Nn => Nn | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
