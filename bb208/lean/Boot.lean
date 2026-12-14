import Rules
import Encoding

/-! Matching the emitted bits against the certified lambda program. -/
set_option autoImplicit false
namespace BBZ.Printer
open Binary Encoding
def stripes (w : Tape) := w.flatMap (fun b => [true,b])

theorem stripes_paint (w) : stuff (stripes w) 0 = paint w := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    change push 1 (push b.toNat (stuff (stripes w) 0)) = _
    rw [ih]; rfl

set_option maxRecDepth 40000 in
set_option maxHeartbeats 8000000 in
theorem emitted_bits : bits initialWord = stripes emitted := by rfl

theorem startCode (w) : start w = ⟨157,0,stuff (bits w) 0⟩ := rfl

theorem startup : Via blank (start initialWord) := by
  rw [startCode,emitted_bits,stripes_paint]
  exact fromBlank

theorem blank_halts : Finish blank (iter D 4 256) :=
  startup.ends evaluator

theorem bb_program : iter D 4 256 < BB 208 := finish_bb blank_halts

theorem bb_bound : iter B (tower (2^2048)) 255 < BB 208 :=
  Nat.lt_trans integer_bound bb_program

end BBZ.Printer
