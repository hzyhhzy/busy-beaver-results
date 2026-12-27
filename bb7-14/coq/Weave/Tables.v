From Coil Require Export Tables.

Definition standard (q:State) (b:bool) : action :=
  match q,b with
 | A,false => left true B | A,true => left false C
 | B,false => left false D | B,true => left false B
 | C,false => right true E | C,true => left true D
 | D,false => left false E | D,true => left false F
 | E,false => right true C | E,true => right false G
 | F,false => right true H | F,true => left true F
 | G,false => right true A | G,true => left true I
 | H,false => right true H | H,true => right true J
 | I,false => left false K | I,true => left true K
 | J,false => right true L | J,true => left true Mm
 | K,false => right true Z | K,true => left true G
 | L,false => left true L | L,true => left true B
 | Mm,false => right true Nn | Mm,true => left false Nn
 | Nn,false => right false H | Nn,true => left false Mm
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
 | K,false => right true L | K,true => left true Mm
 | L,false => left true F | L,true => left false J
 | Mm,false => left false Nn | Mm,true => left true Nn
 | Nn,false => right true Z | Nn,true => left true K
  | Z,_ => right false Z
  end.

Definition rename q := match q with
 | A => H | B => J | C => Mm | D => Nn | E => L | F => B | G => D | H => F | I => E | J => C | K => G | L => A | Mm => I | Nn => K | Z => Z end.
Lemma iso : isocode body standard rename false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.
Lemma entry : runs body 99 (blank L) (X 0 0 (V (R (c0 (ones 8 (R nil)))))).
Proof. reflexivity. Qed.
Print Assumptions iso.
Print Assumptions entry.

Definition ret k := down diag3 idle k (tower diag3 k 0).
Definition rcost k := prices diag3 base_fee 0 k 0 +
          tails 0 diag3 base_fee (fun _=>0) k (tower diag3 k 0).
Definition turn n:=ret (n+2).
Definition fee n:=20*n+54+rcost (n+2).
Definition batch n:=Nat.iter (n+2) turn 7.
Definition price n:=14*n+59+base_fee 0+spent turn fee (n+2) 7.
Definition before := Nat.iter 8 batch 7.
Definition final := turn before.
Definition duration:=99+(base_fee 0+(spent batch price 8 7+(fee before+(6*final+25)))).
Definition points:=2*final+8.
