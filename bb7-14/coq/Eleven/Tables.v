From Twelve Require Export Charges.
(* Only A through K occur before the halt. L is an unused constructor
   of the common twelve-state execution framework. *)

Definition listed (q:State) (b:bool) : action :=
  match q,b with
  | A,false => left true E | A,true => left true B
  | B,false => right true C | B,true => left false A
  | C,false => left true A | C,true => right true J
  | D,false => right true B | D,true => right true H
  | E,false => left true F | E,true => left true E
  | F,false => right true G | F,true => left false E
  | G,false => right true D | G,true => right true G
  | H,false => left false I | H,true => left true F
  | I,false => right false C | I,true => left true I
  | J,false => right true K | J,true => right false G
  | K,false => right true Z | K,true => left false B
  | L,_ | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition c4 (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => right true A
  | B,false => right true I | B,true => right true C
  | C,false => left false D | C,true => left true G
  | D,false => right false E | D,true => left true D
  | E,false => left true J | E,true => right true F
  | F,false => right true K | F,true => right false A
  | G,false => right true A | G,true => left false H
  | H,false => left true G | H,true => left true H
  | I,false => right true E | I,true => left false J
  | J,false => left true H | J,true => left true I
  | K,false => right true Z | K,true => left false I
  | L,_ | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition c4Map q := match q with
  | A => G | B => D | C => H | D => I | E => C | F => J | G => F | H => E | I => B | J => A | K => K | _ => q end.
Lemma c4_ok : isocode c4 listed c4Map false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

Definition emberG (q:State) (b:bool) : action :=
  match q,b with
  | A,false => left true B | A,true => left true E
  | B,false => left false C | B,true => left true E
  | C,false => right true C | C,true => right true D
  | D,false => right true A | D,true => left true J
  | E,false => left false F | E,true => left false E
  | F,false => right true G | F,true => left false I
  | G,false => right true H | G,true => right true Z
  | H,false => right true F | H,true => right true C
  | I,false => right false C | I,true => right false D
  | J,false => right true I | J,true => left false K
  | K,false => left false J | K,true => left false J
  | L,_ | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition emberJ (q:State) (b:bool) : action :=
  match q,b with
  | A,false => left true B | A,true => left true G
  | B,false => left true C | B,true => left true G
  | C,false => right true D | C,true => right true Z
  | D,false => right true H | D,true => right true E
  | E,false => right true E | E,true => right true F
  | F,false => right true A | F,true => left true J
  | G,false => left false H | G,true => left false G
  | H,false => right true C | H,true => left false I
  | I,false => right false E | I,true => right false F
  | J,false => right true I | J,true => left false K
  | K,false => left false J | K,true => left false J
  | L,_ | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition rawG (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => left true D
  | B,false => left true I | B,true => left true C
  | C,false => left false E | C,true => left false C
  | D,false => right true F | D,true => left false H
  | E,false => right true J | E,true => left false F
  | F,false => right false G | F,true => right false A
  | G,false => right true G | G,true => right true A
  | H,false => left false D | H,true => left false D
  | I,false => left false G | I,true => left true C
  | J,false => right true K | J,true => right true Z
  | K,false => right true E | K,true => right true G
  | L,_ | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition rawJ (q:State) (b:bool) : action :=
  match q,b with
  | A,false => right true B | A,true => left true D
  | B,false => left true I | B,true => left true C
  | C,false => left false E | C,true => left false C
  | D,false => right true F | D,true => left false H
  | E,false => right true J | E,true => left false F
  | F,false => right false G | F,true => right false A
  | G,false => right true G | G,true => right true A
  | H,false => left false D | H,true => left false D
  | I,false => left true J | I,true => left true C
  | J,false => right true K | J,true => right true Z
  | K,false => right true E | K,true => right true G
  | L,_ | Mm,_ | Nn,_ | Z,_ => right false Z
  end.

Definition rawGMap q := match q with
  | A => D | B => A | C => E | D => J | E => F | F => I | G => C | H => K | I => B | J => G | K => H | _ => q end.
Lemma rawG_ok : isocode rawG emberG rawGMap false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

Definition rawJMap q := match q with
  | A => F | B => A | C => G | D => J | E => H | F => I | G => E | H => K | I => B | J => C | K => D | _ => q end.
Lemma rawJ_ok : isocode rawJ emberJ rawJMap false.
Proof. constructor; [reflexivity|intros []; discriminate || contradiction|intros [] [] Hq; reflexivity || contradiction]. Qed.

Definition raw (v:bool) := if v then rawJ else rawG.
Definition ember (v:bool) := if v then emberJ else emberG.
Definition change_name (v:bool) := if v then rawJMap else rawGMap.
Lemma iso v : isocode (raw v) (ember v) (change_name v) false.
Proof. destruct v; [exact rawJ_ok|exact rawG_ok]. Qed.

Print Assumptions c4_ok.
Print Assumptions iso.
