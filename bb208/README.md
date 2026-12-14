# A 208-state Busy Beaver lower bound at the level of $Z_\omega$ · [中文版](README.zh-CN.md)

[Transition table](machine.tm) · [Integer rules](integer.py) · [λ program](program.lam) · [Mathematical proof](theory.md) · [Machine proof](machine.md) · [FGH comparison](hierarchy.md) · [Lean proof](lean/README.md) · [Verifier](verify.py) · [Credits](ATTRIBUTION.md)

$$
\boxed{\displaystyle BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255)}
$$

Here $Z_\omega$ is the union of classical finite-order arithmetics with extensionality, induction and full comprehension. $\mathrm{PTO}$ denotes the proof-theoretic ordinal. In the fast-growing hierarchy (FGH) we use $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$. Thus the bound starts at 255 and iterates the function at $\mathrm{PTO}(Z_\omega)$ exactly 255 times. No large cardinal axiom is required.

## How the bound is obtained

1. The [integer rules](integer.py) store a previous table, a level and a map in each row. A call can append identity rows at a lower level or return to a saved table with a translated copy of the current one. [Part I](theory.md) proves termination and shows that the empty-table counter eventually strictly dominates every $Z_\omega$-provably total unary numerical program.
2. [Part II](machine.md) proves that the binary machine starts on a blank tape, iterates an accelerated integer program 256 times and halts. Its first iteration exceeds a tower of twos of height $2^{2048}$. Each unit of output costs at least one machine step.
3. [Part III](hierarchy.md) gives fundamental sequences for the call trees, identifies their limiting order type with $\mathrm{PTO}(Z_\omega)$ and compares the remaining 255 iterations with the FGH. The direct comparison uses $F_{\mathrm{PTO}(Z_\omega)}(n)<B(16n+19)$ at every input.

## Lean formalization

[BB208.lean](lean/BB208.lean) proves the blank-tape bound for the explicit hierarchy. The same 255 iterations work for **every starting value from 8 through $2^{2048}$**, even with an outer tower of twos whose height is the result. For the stronger bound see [the machine theorem](lean/BB208.lean) and [Part III, Section 5](hierarchy.md#5-the-255-iterations).

The formal proof includes the hierarchy equations, eventual domination of every $Z_\omega$-provably total numerical program and the embedding of provable well-orders in the tree order. The reverse ordinal comparison, by proving well-foundedness separately for each fixed root height inside finite-order arithmetic, is a paper argument. [Scope and module guide](lean/README.md)

Run the proof from this directory with Lean 4.33.1 and Python 3.10 or later.

```sh
python -B lean/check.py --replay
```

## Reproduce the finite checks

From this directory, with Python 3.10 or later and no dependencies, run

```sh
python -B integer.py
python -B verify.py
```

Use ordinary assertion-enabled Python. The first command checks only tiny inputs. The second starts on a two-way infinite blank tape in state 0 at position 0. Each line of [machine.tm](machine.tm) gives the state and its actions on 0 and 1. For example, `1R135` writes 1, moves right and enters state 135. The halt exit `H` is separate from the 208 working states.

| Check | Result |
| --- | --- |
| Initialization | 10,980,963 steps, head at 7, state 157 |
| Tape at that point | 4,632 encoded bits starting at 7, zeros everywhere else |
| Local simulations | 68 windows, each taking at most 18 binary steps |
| SHA-256 of the table with LF endings | `42a1f3b3e35442bb5a4df304f636231e1952393ee124cde3ada910bc74759b11` |

The [certificate](certificate) contains the startup data, grammar, second table format, logical entry points, four-symbol reference rules and local windows. The verifier replays the startup and checks every window. The proof establishes coverage and termination for the entire remaining computation.

The construction uses 208 working states. Its optimality remains open.
