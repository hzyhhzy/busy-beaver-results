From Twelve Require Export Charges.
From Higher Require Import Core.

Definition flare (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => left true C
  | B,false => left true A | B,true => right true A
  | C,false => left true B | C,true => left true D
  | D,false => left false E | D,true => left false D
  | E,false => right true F | E,true => left false H
  | F,false => right true F | F,true => right true G
  | G,false => right true Z | G,true => left true E
  | H,false => right false J | H,true => right false I
  | I,false => right true C | I,true => left true K
  | J,false => right true J | J,true => right true I
  | K,false => right true H | K,true => left false L
  | L,false => left false K | L,true => left false K
  | Mm,_ | Nn,_ | Z,_ => right false Z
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
  | K,false => right true Z | K,true => left true E
  | L,false => right true I | L,true => left true B
  | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition rename q := match q with
  | A => I | B => C | C => D | D => K | E => E | F => H | G => J | H => L | I => B | J => F | K => G | L => A | Mm => Mm | Nn => Nn | Z => Z end.
Lemma iso : isocode body flare rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Print Assumptions iso.
