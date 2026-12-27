From Wide Require Export Core.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => right true C
 | B,false => left true D | B,true => left false B
 | C,false => right true D | C,true => right true E
 | D,false => right true A | D,true => left true A
 | E,false => right false F | E,true => right false E
 | F,false => left true G | F,true => right false H
 | G,false => left true G | G,true => left true I
 | H,false => left false J | H,true => left false K
 | I,false => right true Z | I,true => right true F
 | J,false => left true J | J,true => left true K
 | K,false => left true C | K,true => right true L
 | L,false => left true H | L,true => right false Mm
 | Mm,false => right false L | Mm,true => right false L
  | Nn,_ => left false Z
  | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true D
 | B,false => left true I | B,true => left true C
 | C,false => left false E | C,true => left false C
 | D,false => right true F | D,true => left false H
 | E,false => right true J | E,true => left false F
 | F,false => right false G | F,true => right false A
 | G,false => right true G | G,true => right true A
 | H,false => left false D | H,true => left false D
 | I,false => left true L | I,true => right true L
 | J,false => right true J | J,true => right true K
 | K,false => left true Z | K,true => left true E
 | L,false => left true Mm | L,true => left true B
 | Mm,false => right true I | Mm,true => right false Mm
  | Nn,_ => right false Z
  | Z,_ => right false Z
  end.

Definition rename q := match q with
  | A => K | B => C | C => E | D => L | E => F | F => H | G => J | H => Mm | I => D | J => G | K => I | L => A | Mm => B | Nn => Nn | Z => Z end.
Lemma iso : isocode body standard rename true.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma confined q b : q<>Nn ->
 match standard q b with left _ r|right _ r => r<>Nn end.
Proof. intros H. destruct q,b;cbn;discriminate || contradiction. Qed.
Print Assumptions confined.
Print Assumptions iso.
