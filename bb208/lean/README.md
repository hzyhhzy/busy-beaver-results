# Lean proof of the 208-state bound · [中文版](README.zh-CN.md)

[Machine](../machine.tm) · [Main theorems](BB208.lean) · [Proof checker](check.py) · [Paper](../hierarchy.md) · [Overview](../README.md)

The formal conclusion for the hierarchy of the ordered call trees is

```lean
theorem bb208 : successorFunction 255 < Binary.BB 208 := Fast.bb208
```

[Hierarchy.lean](Hierarchy.lean) defines `successorFunction n` as `iter limitFunction n n`. The latter starts at $n$ and applies the function of the limit order exactly $n$ times. The order and its fundamental sequences are fixed by the construction. With the identification in [Part III, Section 2](../hierarchy.md#2-identifying-the-ordinal), the result reads

$$
BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255).
$$

## Reproduce the proof

Use Python 3.10 or later and Lean 4.33.1. The only Lean dependency is the bundled standard library. From this directory, with Elan installed, run

```sh
python -B check.py --replay
```

Alternatively add `--lean-bin PATH` where PATH is the toolchain directory containing the Lean executable. The script compares both actions of all 208 rows of [machine.tm](../machine.tm) with [Machine.lean](Machine.lean), recomputes the packed program, builds every project module in a fresh temporary directory and audits the declarations in [BB208.lean](BB208.lean). Warnings are errors. Each invocation runs with one Lean worker. The optional `--replay` runs the source of the toolchain's LeanChecker on the single target `BB208` with `--fresh`, rechecking all declarations including imports from an empty environment. It requires the Lean distribution with sources. A successful run ends with

```text
Verified 65 modules and 12 theorem reports.
```

The table packing and emitted-bit equalities use no axioms. The remaining reports use only `propext`, `Classical.choice` and `Quot.sound`. There are no extra axioms about arithmetic, termination, proof strength or large cardinals.

## Theorems and scope

| Declaration in namespace `BBZ` | Statement |
| --- | --- |
| [`machine`](BB208.lean) | One explicit halting time for the blank tape, with the whole chain of bounds below. |
| [`bb208`, `large_input`](BB208.lean) | The 255-fold bound at 255 and the stronger tower bound at $2^{2048}$. |
| [`comparison`](BB208.lean) | For $n\ge3$, $B(n)<\mathrm{limitFunction}(n)<B(16n+19)$. The right inequality holds for every $n$. |
| [`dominance`](BB208.lean) | Every unary numerical program provably total in the specified $Z_\omega$ calculus is eventually strictly dominated by `limitFunction`. |
| [`Fast.not_provable`](Lower.lean) | There is no such totality proof for `limitFunction` itself. |
| [`Paths.hierarchy`](Equations.lean) | The path order is a well-order. The functions satisfy the zero, successor and cofinal limit equations on its cuts. |
| [`Paths.bounded_embedding`](UnionOrder.lean) | Every presented linear order with a proof of the least-element property embeds strictly below a fixed root in the union. |

The arithmetic syntax is explicit. [Language.lean](Language.lean), [Arithmetic.lean](Arithmetic.lean) and [Calculus.lean](Calculus.lean) define the finite proofs, including extensionality, full comprehension and induction at arbitrary finite types. [FiniteProofs.lean](FiniteProofs.lean) defines a program by a bounded arithmetic test of a trace, output and input, with its usual numerical graph. [OrderProof.lean](OrderProof.lean) represents a comparison of two natural numbers by a bounded test with an existential certificate. Its well-order statement excludes a nonempty set with no least element. The embedding proof assumes comparability in the standard presentation and derives the rank bound from the actual proof.

**Scope of the ordinal identification.** Lean constructs the well-order, gives its fundamental sequences, proves the above numerical estimates, and proves the lower comparison with all the presented provable orders. The converse comparison requires internal proofs, one for each fixed height, that the corresponding root order is well-founded in finite-order arithmetic. This last syntactic construction is given [on paper](../hierarchy.md#2-identifying-the-ordinal). It is not a Lean hypothesis or a formalized equality of abstract ordinals. The program-domination theorem is independent of that identification.

## Following the computation

Let $H(0)=1$, $H(x+1)=2^{H(x)}$. Here $D$ is the accelerated integer program and $B$ is the original counter. For every $8\le n\le 2^{2048}$ the **same** computation satisfies

$$
\begin{aligned}
BB(208)&\ge\mathrm{time}(M_{208})>D^{[256]}(4)\\
 &>B^{[255]}(H(2^{2048}))\\
 &\ge H\!\left(\mathrm{limitFunction}^{[255]}(n)\right).
\end{aligned}
$$

1. [Rows](Rows.lean), [Return](Return.lean), [Values](Values.lean), [Prescription](Prescription.lean) and [Access](Access.lean) prove accessibility of the full call tree, with all growth indices. [Counting](Counting.lean) and [Estimates](Estimates.lean) define the counter and bound the effects of its child calls.
2. [Worlds](Worlds.lean) through [Witness](Witness.lean) interpret finite proofs with saved rows. The numerical mode bounds witnesses and the order mode bounds provable orders. [Paths](Paths.lean), [Embedding](Embedding.lean), [UnionOrder](UnionOrder.lean) and [Segments](Segments.lean) construct the well-order and its increasing initial segments.
3. [Obligations](Obligations.lean), [Proxies](Proxies.lean), [Mirrors](Mirrors.lean) and [Funding](Funding.lean) simulate a hierarchy step with linear overhead in the root height. [Diagonal](Diagonal.lean) iterates the comparison. [Lower](Lower.lean) proves the converse numerical estimate.
4. [Joint](Joint.lean) through [Accelerate](Accelerate.lean) justify the integer driver and the initial tower. [Head](Head.lean) through [Driver](Driver.lean) verify the actual closed term in [Program](Program.lean), including all continuations.
5. [Binary](Binary.lean) defines the two-sided binary tape and the maximum halting time. Each packed action writes, moves, then enters its next state. All destination codes at least the working-state count designate the single halt exit. [Window](Window.lean) and [Windows](Windows.lean) certify the local steps with arbitrary outer tape. [Scans](Scans.lean) through [Encoding](Encoding.lean) verify the evaluator for arbitrary inputs satisfying its invariants.
6. [Printer](Printer.lean), [Grammar](Grammar.lean), [Rules](Rules.lean) and [Boot](Boot.lean) prove initialization from the blank tape by induction over the writer grammar. The emitted bits match the program by kernel reduction. The Python simulation of the startup in [verify.py](../verify.py) is a separate check.

The nine modules `SyntaxO`, `Quotient`, `Exchange`, `Swap`, `ExtCollection`, `Extensional`, `Language`, `Arithmetic` and `Calculus` reproduce the [finite-order syntax and proof transformations](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543/finite-order/lean). The proof here is self-contained. See [attribution](../ATTRIBUTION.md) for the source of the adapted writer and evaluator routines.
