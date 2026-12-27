From Weave Require Export Tables.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true B | A,true => left true C
 | B,false => left true D | B,true => right true Z
 | C,false => left false E | C,true => left false C
 | D,false => left false F | D,true => left false D
 | E,false => left false G | E,true => left false H
 | F,false => left true E | F,true => right true A
 | G,false => right true I | G,true => right false F
 | H,false => right true J | H,true => left true H
 | I,false => right true G | I,true => left true E
 | J,false => right true J | J,true => right true K
 | K,false => right true L | K,true => left true Mm
 | L,false => left true L | L,true => left true C
 | Mm,false => right true Nn | Mm,true => left false Nn
 | Nn,false => right false J | Nn,true => left false Mm
  | Z,_ => right false Z
  end.

Definition body (q:State) (b:bool) : action :=
  match q,b with
 | A,false => right true A | A,true => right true B
 | B,false => right true E | B,true => left true C
 | C,false => right true D | C,true => left false D
 | D,false => right false A | D,true => left false C
 | E,false => left true E | E,true => left true F
 | F,false => left false G | F,true => left false F
 | G,false => left false I | G,true => left false H
 | H,false => right true A | H,true => left true H
 | I,false => right true J | I,true => right false K
 | J,false => right true I | J,true => left true G
 | K,false => left true G | K,true => right true L
 | L,false => right true Mm | L,true => left true F
 | Mm,false => left true Nn | Mm,true => right true Z
 | Nn,false => left false K | Nn,true => left false Nn
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => J | B => K | C => Mm | D => Nn | E => L | F => C | G => E | H => H | I => G | J => I | K => F | L => A | Mm => B | Nn => D | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 27 (blank L) (X 0 0 (V (R (R nil)))).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.

Definition batch_price n:=10*n+45+base_fee 0+spent turn fee (n+2) 7.
Definition seed:=batch 7.
Definition quantity:=2*seed+7.
Definition final:=Nat.iter quantity batch 7.
Definition duration:=27+(base_fee 0+(batch_price 7+
   ((6*seed+55)+(base_fee 0+(spent batch batch_price quantity 7+(4*final+18)))))).
Definition points:=2*final+9.
