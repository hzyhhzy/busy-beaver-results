From Horn Require Export Results.
From Higher Require Import Brass BrassScale.

Definition bell (q:State) (b:bool) :=
  match q,b with
  | A,false => right true A | A,true => right true I
  | B,false => right false H | B,true => left false C
  | C,false => right true B | C,true => left false Mm
  | D,false => left false K | D,true => left true D
  | E,false => right true E | E,true => right false L
  | F,false => right true E | F,true => left false G
  | G,false => right false Mm | G,true => left false D
  | H,false => right false K | H,true => left false H
  | I,false => right true J | I,true => left true B
  | J,false => left true K | J,true => left true H
  | K,false => left false A | K,true => left true L
  | L,false => right true Nn | L,true => left true Mm
  | Mm,false => left false F | Mm,true => left false B
  | Nn,false => right true Z | Nn,true => left true G
  | Z,_ => right false Z
  end.
Definition bellA (q:State) (b:bool) :=
  match q,b with
  | A,false => left true B | A,true => left true I
  | B,false => left false C | B,true => left true E
  | C,false => right true C | C,true => right true D
  | D,false => right true A | D,true => left true G
  | E,false => right true J | E,true => left true F
  | F,false => left false Mm | F,true => left false G
  | G,false => right false I | G,true => left false H
  | H,false => right true G | H,true => left false F
  | I,false => right false B | I,true => left false I
  | J,false => right true Z | J,true => left true K
  | K,false => right false F | K,true => left false L
  | L,false => left false B | L,true => left true L
  | Mm,false => right true Nn | Mm,true => left false K
  | Nn,false => right true Nn | Nn,true => right false E
  | Z,_ => right false Z
  end.
Definition bellR q :=
  match q with
  | A => C | B => G | C => H | D => L | E => Nn | F => Mm | G => K | H => I | I => D | J => A | K => B | L => E | Mm => F | Nn => J
  | Z => Z end.

Definition chime (q:State) (b:bool) :=
  match q,b with
  | A,false => right true A | A,true => right true I
  | B,false => right false H | B,true => left false C
  | C,false => right true B | C,true => left false Mm
  | D,false => left false K | D,true => left true D
  | E,false => right true E | E,true => right false L
  | F,false => right true E | F,true => left false G
  | G,false => right false Mm | G,true => left false D
  | H,false => right false K | H,true => left false H
  | I,false => right true J | I,true => left true B
  | J,false => left true K | J,true => left true H
  | K,false => left false A | K,true => left true Nn
  | L,false => right true Z | L,true => right true K
  | Mm,false => left false F | Mm,true => left false B
  | Nn,false => left false D | Nn,true => left true Mm
  | Z,_ => right false Z
  end.
Definition chimeA (q:State) (b:bool) :=
  match q,b with
  | A,false => left true B | A,true => left true I
  | B,false => left false C | B,true => left true E
  | C,false => right true C | C,true => right true D
  | D,false => right true A | D,true => left true G
  | E,false => left false J | E,true => left true F
  | F,false => left false K | F,true => left false G
  | G,false => right false I | G,true => left false H
  | H,false => right true G | H,true => left false F
  | I,false => right false B | I,true => left false I
  | J,false => left false B | J,true => left true J
  | K,false => right true L | K,true => left false Nn
  | L,false => right true L | L,true => right false Mm
  | Mm,false => right true Z | Mm,true => right true B
  | Nn,false => right false F | Nn,true => left false J
  | Z,_ => right false Z
  end.
Definition chimeR q :=
  match q with
  | A => C | B => G | C => H | D => J | E => L | F => K | G => Nn | H => I | I => D | J => A | K => B | L => Mm | Mm => F | Nn => E
  | Z => Z end.

Definition machine (long:bool) := if long then chime else bell.
Definition norm (long:bool) := if long then chimeA else bellA.
Definition labels (long:bool) := if long then chimeR else bellR.
Lemma code p : isocode (machine p) (norm p) (labels p) false.
Proof. destruct p;constructor;try reflexivity;try (intros [];discriminate || contradiction);intros [] [] Hq;reflexivity || contradiction. Qed.
Print Assumptions code.
