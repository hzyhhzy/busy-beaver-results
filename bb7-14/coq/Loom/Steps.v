From Twelve Require Export Charges.
From Higher Require Export Core.

Fixpoint down (f g:nat->nat) k n :=
  match k with
  | 0 => g n
  | S i => down f g i (tower f (S i) n)
  end.
Fixpoint tails b (f p e:nat->nat) k n :=
  match k with
  | 0 => e n
  | S i => 2*n+8*(2*i+b)+10+spent (tower f i) (prices f p b i) (n+2) 0 +
              tails b f p e i (tower f (S i) n)
  end.

Definition r_one n:=4*n+14.
Definition diag n:=down add2 add2 (S n) 0.
Definition fee0 n:=20*n+38+tails 1 add2 ot r_one (S n) 0.
Definition idle n:nat:=n.
Definition descent k:=down diag idle k 0.
Definition inner_time k:=tails 0 diag fee0 (fun _=>0) k 0.
Definition turn n := descent (n+3).
Definition pay n := 20*n+65+inner_time (n+3).
Definition seed13 := descent 1.
Definition seed14 := descent 3.
Definition turns13 := (2*seed13+3)/3.
Definition turns14 := (2*seed14+6)/3.
Definition value13 := Nat.iter turns13 turn seed13.
Definition value14 := Nat.iter turns14 turn 0.
Definition score13 := 2*value13+8.
Definition score14 := 2*value14+7.
Definition fees k n extra := spent turn pay k n + (4*Nat.iter k turn n + extra).
Definition time13 := 29 + (inner_time 1 + ((6*seed13+43) +
                     (inner_time 1 + fees turns13 seed13 15))).
Definition time14 := 86 + (inner_time 3 + ((6*seed14+27) + fees turns14 0 14)).
