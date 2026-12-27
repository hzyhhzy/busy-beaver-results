From Twelve Require Export Congruence.

Definition stack13 (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right false B | A,true => right false H
  | B,false => right true C | B,true => left false J
  | C,false => left true D | C,true => right true A
  | D,false => right true Z | D,true => left false E
  | E,false => left false F | E,true => left true D
  | F,false => left false G | F,true => left true E
  | G,false => right true H | G,true => left false K
  | H,false => right true I | H,true => right true H
  | I,false => right true B | I,true => right true L
  | J,false => left true K | J,true => left true B
  | K,false => left true G | K,true => left true K
  | L,false => left false Mm | L,true => left true G
  | Mm,false => right false C | Mm,true => left true Mm
  | Nn,_ | Z,_ => right false Z
  end.

Definition code13 (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => right true A
  | B,false => right true I | B,true => right true C
  | C,false => left false D | C,true => left true G
  | D,false => right false E | D,true => left true D
  | E,false => left true K | E,true => right true F
  | F,false => right false I | F,true => right false A
  | G,false => right true A | G,true => left false H
  | H,false => left true G | H,true => left true H
  | I,false => right true E | I,true => left false J
  | J,false => left true H | J,true => left true I
  | K,false => right true Z | K,true => left false L
  | L,false => left false Mm | L,true => left true K
  | Mm,false => left false G | Mm,true => left true L
  | Nn,_ | Z,_ => right false Z
  end.

Definition name13 q := match q with
  | A => H | B => I | C => L | D => Mm | E => C | F => A | G => G | H => K | I => B | J => J | K => D | L => E | Mm => F | _ => q end.
Lemma code13_ok : isocode code13 stack13 name13 false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

Definition delay14 (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right false B | A,true => right true Z
  | B,false => left true C | B,true => right false G
  | C,false => left true D | C,true => left false D
  | D,false => left false E | D,true => left false K
  | E,false => left true F | E,true => left true E
  | F,false => right true G | F,true => right true I
  | G,false => right true H | G,true => right true G
  | H,false => right true L | H,true => right true I
  | I,false => left false J | I,true => left true Mm
  | J,false => right false K | J,true => left true J
  | K,false => left false D | K,true => right true B
  | L,false => right true Mm | L,true => left false Nn
  | Mm,false => right true A | Mm,true => left false E
  | Nn,false => right true D | Nn,true => left true L
  | Z,_ => right false Z
  end.

Definition code14 (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => right true A
  | B,false => right true I | B,true => right true C
  | C,false => left false D | C,true => left true L
  | D,false => right false E | D,true => left true D
  | E,false => left false K | E,true => right true F
  | F,false => left true Mm | F,true => right false A
  | G,false => right true A | G,true => right true C
  | H,false => left true G | H,true => left true H
  | I,false => right true L | I,true => left false J
  | J,false => right true K | J,true => left true I
  | K,false => left false H | K,true => left false E
  | L,false => right true Nn | L,true => left false H
  | Mm,false => left true K | Mm,true => left false K
  | Nn,false => right false F | Nn,true => right true Z
  | Z,_ => right false Z
  end.

Definition name14 q := match q with
  | A => G | B => H | C => I | D => J | E => K | F => B | G => F | H => E | I => L | J => Nn | K => D | L => Mm | Mm => C | Nn => A | _ => q end.
Lemma code14_ok : isocode code14 delay14 name14 false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

Definition wide (w:bool) := if w then code14 else code13.
Definition delay (w:bool) := if w then 4 else 2.
Lemma delay_bound w : delay w <= 4.
Proof. destruct w; unfold delay; lia. Qed.
Print Assumptions code13_ok.
Print Assumptions code14_ok.
