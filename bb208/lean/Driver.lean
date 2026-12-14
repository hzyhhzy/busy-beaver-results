import Schedule

/-! Four applications of the numeral transformer give four to the
    fourth power iterations, followed by observation on two markers. -/
set_option autoImplicit false
namespace BBZ.Head
noncomputable section
variable {e : Env} {p q : E} {k : Nat}

def block (k : Nat) := each fun x => Num x ⇾ Num (iter D x k)

theorem four_blocks (a : Has e p (Num 4)) (b : Has e q (block k)) :
    Has e (p ⬝ q) (block (k*4)) := by
  apply universal; intro x
  let P := fun i => Num (iter D x (k*i))
  have st : Has e q (Step P) := by
    apply universal; intro i
    unfold P
    rw [Nat.mul_succ,iter_add]
    exact b.special _
  exact ap (numeral a P) st

theorem driver_ok (t : Master (.close 0 e)) (r : Has e 1 (Num 4)) :
    Has e driver (block 1) := by
  apply universal; intro x
  have c : Call [] 4 x (D x) := realizes (D_runs x)
  exact ap (ap (selfApp c t) tableEmpty) r

theorem run_ok (t : Master (.close 0 e)) (r : Has e 1 (Num 4)) :
    Has e runTerm (Num (iter D 4 256)) := by
  have h : Has e (1 ⬝ (1 ⬝ (1 ⬝ (1 ⬝ driver)))) (block 256) :=
    four_blocks r (four_blocks r (four_blocks r (four_blocks r (driver_ok t r))))
  exact ap (h.special 4) r

theorem program_ok : Has [] program (Num (iter D 4 256)) := by
  unfold program
  apply lets; apply lets
  exact run_ok (masterVar (j:=0) masterTerm rfl) (lookup (j:=1) rfl four_num)

theorem program_runs : Runs (.close program []) [.mark,.mark] (iter D 4 256) :=
  observe program_ok

end
end BBZ.Head
