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
 | H,false => right true Z | H,true => left false D
 | I,false => right true J | I,true => left true K
 | J,false => left true J | J,true => left true L
 | K,false => right true D | K,true => left false Mm
 | L,false => left false B | L,true => left false L
 | Mm,false => left false K | Mm,true => left false K
  | Nn,_ | Z,_ => right false Z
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
 | L,false => right true Z | L,true => left false H
 | Mm,false => left true G | Mm,true => left true Mm
  | Nn,_ | Z,_ => right false Z
  end.

Definition rename q := match q with
  | A => F | B => I | C => K | D => Mm | E => J | F => L | G => B | H => D | I => G | J => C | K => E | L => H | Mm => A | Nn => Nn | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 29 (blank Mm) (X 2 0 (R nil)).
Proof. reflexivity. Qed.
Lemma confined q b : q<>Nn ->
 match standard q b with left _ r|right _ r => r<>Nn end.
Proof. intros H. destruct q,b;cbn;discriminate || contradiction. Qed.
Print Assumptions confined.
Print Assumptions iso.
Print Assumptions entry.
