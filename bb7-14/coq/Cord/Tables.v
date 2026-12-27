From Wide Require Export Core.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => left true C
 | B,false => right true A | B,true => left false C
 | C,false => left false D | C,true => left false B
 | D,false => right true E | D,true => left false F
 | E,false => right true D | E,true => right true G
 | F,false => right false H | F,true => right false I
 | G,false => right false J | G,true => right false K
 | H,false => right true H | H,true => right true I
 | I,false => right true K | I,true => left true L
 | J,false => right true A | J,true => right true Z
 | K,false => left true A | K,true => left true B
 | L,false => right true F | L,true => left false Mm
 | Mm,false => left false L | Mm,true => left false L
  | Nn,_ | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true C
 | B,false => left true D | B,true => left true E
 | C,false => right true F | C,true => left false G
 | D,false => left true E | D,true => left true H
 | E,false => right true D | E,true => left false H
 | F,false => right false I | F,true => right false A
 | G,false => left false C | G,true => left false C
 | H,false => left false J | H,true => left false E
 | I,false => right true I | I,true => right true A
 | J,false => right true K | J,true => left false F
 | K,false => right true J | K,true => right true L
 | L,false => right false Mm | L,true => right false B
 | Mm,false => right true D | Mm,true => right true Z
  | Nn,_ | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => I | B => K | C => L | D => A | E => B | F => F | G => Mm | H => C | I => H | J => D | K => E | L => G | Mm => J | Nn => Nn | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
