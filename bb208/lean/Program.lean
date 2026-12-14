import Church
import Accelerate

/-! The actual program in de Bruijn syntax. The three closed definitions
    I, P and L are inlined, while R and T remain let-bindings. Each lambda
    block below gives the corresponding local variable names. -/
set_option autoImplicit false
namespace BBZ.Head

def three (x : E) := E.lam (E.lam (E.lam x))
def five (x : E) := E.lam (E.lam (three x))

-- y j s p q
def scanTerm := five (
  less ⬝ 5 ⬝ (15 ⬝ (1 ⬝ 3)) ⬝ 0 ⬝
    (less ⬝ (15 ⬝ (1 ⬝ 3)) ⬝ 5 ⬝ 0 ⬝ (less ⬝ 11 ⬝ 2 ⬝ (1 ⬝ 3) ⬝ 0)))
-- x
def shiftTerm := E.lam (
  2 ⬝ (less ⬝ 7 ⬝ 0 ⬝ 0 ⬝ (13 ⬝ (4 ⬝ 0) ⬝ ident ⬝ scanTerm)))
-- y b c
def copyTerm := three (15 ⬝ (12 ⬝ 2 ⬝ 1 ⬝ 0) ⬝ shiftTerm ⬝ 0)
-- z i l g m
def pairTerm := five (
  less ⬝ (6 ⬝ 3) ⬝ 3 ⬝ 0 ⬝ (less ⬝ (1 ⬝ 3) ⬝ 3 ⬝ 0 ⬝
      (13 ⬝ 13 ⬝ copyTerm ⬝ (0 ⬝ 0) ⬝ 7)))
-- v a k f u
def rowTerm := five (4 ⬝ 0 ⬝ ident ⬝ pairTerm)
def loopTerm : E := 2 ⬝ 1 ⬝ ident ⬝ rowTerm
-- y b c
def extendTerm := three (0 ⬝ 4 ⬝ 3 ⬝ (pred ⬝ 7) ⬝ 1 ⬝ (4 ⬝ 2 ⬝ 1 ⬝ 0))
-- q e x
def nextTerm := three (2 ⬝ extendTerm ⬝ (7 ⬝ 7 ⬝ 1 ⬝ 0 ⬝ (pred ⬝ 4)))
-- e x
def finalTerm := E.lam (E.lam (0 ⬝ 0))
-- environment r h n w t
def growTerm : E := 0 ⬝ (1 ⬝ nextTerm) ⬝ finalTerm ⬝ 3 ⬝ 0
-- t w n h
def mainTerm := E.lam (three (E.lam growTerm ⬝ loopTerm))
def emptyTerm := three 2
-- environment T R
def driver : E := 0 ⬝ 0 ⬝ emptyTerm ⬝ 1
def runTerm : E := 1 ⬝ (1 ⬝ (1 ⬝ (1 ⬝ driver))) ⬝ 1
def program := E.lam (E.lam runTerm ⬝ mainTerm) ⬝ four

end BBZ.Head
