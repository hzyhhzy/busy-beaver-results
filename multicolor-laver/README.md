# Laver-table Busy Beaver bounds for 3–10 symbols · [中文](README.zh-CN.md)

The smallest blank-tape constructions in this collection above the index of $J_{13}(\gamma_{16})$ use **9, 7, 5, 5, 4, 4, 3 and 3 working states** for 3 through 10 symbols, respectively. Global minimality is open. At equal state count the table compares the first successful trial order. The two 7-state, 4-symbol machines are still unranked.

[All 61 programs and their proofs](machines.tsv) · [Finite checks](verify.py) · [Ordered stack](ordered/proof.zh-CN.md) · [Endpoint identities](ordered/endpoints.zh-CN.md) · [Binary search scope](binary/README.zh-CN.md)

## Fewest states found for each alphabet

Write $\star_n$ for the operation in the ordinary Laver table of width $2^n$. The first order at which row $a$ has period $2^r$ is $q(a,r)$, and $q(r)=q(1,r)$. Here 0 is the zero residue. The two triple-width programs test widths $3\cdot 2^n$ using the row recursion described in [the proof](ordered/triple.zh-CN.md). Their intervals bound the exponent $n$.

| Symbols | States | First successful order or proven interval | Proof (Chinese) | Machine |
|---:|---:|---|---|---|
| 3 | 9 | $q(5,3)$ | [ordinary](ordered/cursor.zh-CN.md) | [cursor-9x3](ordered/cursor-9x3/machine.txt) |
| 4 | 7 | $q(6,q(6,3))$ | [ordinary](ordered/turn.zh-CN.md) | [turn-7x4](ordered/turn-7x4/machine.txt) |
| 4 | 7 | $[q(5,3)+1, q(5)]$ | [triple width](ordered/triple-criterion.zh-CN.md) | [triple-7x4](ordered/triple-7x4/machine.txt) |
| 5 | 5 | $[q(6,3)-1,q(5,3)]$ | [triple width](ordered/solo.zh-CN.md) | [solo-5x5](ordered/solo-5x5/machine.txt) |
| 6 | 5 | $q(5,q(6,3))$ | [ordinary](ordered/bridge.zh-CN.md) | [sixfold-5x6](ordered/sixfold-5x6/machine.txt) |
| 7 | 4 | $q(5,q(6,3))$ | [ordinary](ordered/bridge.zh-CN.md) | [bridge-4x7](ordered/bridge-4x7/machine.txt) |
| 8 | 4 | $\min\{n: ((5\star_n6)\star_n5)\star_n8\ne0\}$ | [ordinary](ordered/cascade.zh-CN.md) | [cascade-4x8](ordered/cascade-4x8/machine.txt) |
| 9 | 3 | $q(6,q(6,3))$ | [ordinary](ordered/tail.zh-CN.md) | [tail-3x9](ordered/tail-3x9/machine.txt) |
| 10 | 3 | $\min\{n: (((5\star_n6)\star_n5)\star_n3)\star_n4\ne0\}$ | [ordinary](ordered/lower.zh-CN.md) | [lower-3x10](ordered/lower-3x10/machine.txt) |

Under I3, all endpoints in the table exist. Each program starts in A on a two-way infinite blank tape and takes strictly more steps than its first successful order. Thus an exact endpoint or a proved lower endpoint gives a strict Busy Beaver lower bound. Individual proofs also give stronger runtime estimates. The index of $J_{13}(\gamma_{16})$ is $q(13,17)-1<q(6,3)-1$. See [critical point comparisons](https://github.com/hzyhhzy/laver-table-results/tree/main/endpoints) and [the order convention](https://github.com/hzyhhzy/laver-table-results/tree/main/busy-beaver).

* **Four symbols.** The ordinary program first succeeds at $q(6,q(6,3))$. The [triple-width program](ordered/triple.zh-CN.md) cannot succeed at $q(5,3)$. If it succeeds before the ordinary program, $n-q(5,3)$ must be odd and both [remaining cell conditions](ordered/triple-criterion.zh-CN.md#仍可能提前停机的阶) must hold. Its exact order remains open.
* **Five symbols.** The [five-state machine](ordered/solo.zh-CN.md) tests widths $3\cdot 2^n$. The exact first successful $n$ is unknown. Even at the lower endpoint, the runtime exceeds $q(6,3)$. A [six-state program](ordered/mixed.zh-CN.md) reaches $q(5,q(6,3))$.
* **Six, seven, eight and ten symbols.** [One 4-huge cardinal suffices](ordered/four-huge.zh-CN.md) to prove that all four machines halt after more than $q(16)$ steps. Under I3, their first successful orders [lie strictly between $q(16)$ and $q(17)$](ordered/q16-q17.zh-CN.md). The six- and seven-symbol programs both reach $q(5,q(6,3))$. The ten-symbol order is strictly higher, and the eight-symbol order is higher still. The upper bound $q(17)$ applies only to table orders.
* **Two symbols.** [Goucher and GPT Astra](https://github.com/apgoucher/wa0_beeper/blob/master/q5/README.md) obtained $BB(24)>q(5)$. The [local search](binary/README.zh-CN.md) found no qualifying 23-state program. The [weaker 24-state variant](binary/row6.zh-CN.md) is included separately.

## Requiring at least $q(5)$

Each entry links a witness. The four-symbol entry counts only machines proved to meet the threshold.

| Symbols | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| States | [11](ordered/mixed-11x3/machine.txt) | [8](ordered/wide-8x4/machine.txt) | [6](ordered/mixed-6x5/machine.txt) | [5](ordered/sixfold-5x6/machine.txt) | [4](ordered/bridge-4x7/machine.txt) | [4](ordered/cascade-4x8/machine.txt) | [4](ordered/compose-4x9/machine.txt) | [3](ordered/lower-3x10/machine.txt) |

With one additional state, the [four-state composition programs](ordered/compose.zh-CN.md) exceed three iterations of $q$ starting at 5 with nine symbols and 62 iterations with ten symbols. See also [self-application](ordered/cascade.zh-CN.md), [mixed inputs](ordered/mixed.zh-CN.md) and [the comparison between three thresholds](ordered/tail.zh-CN.md).

## Files and reproduction

The [index](machines.tsv) lists the endpoint, proof, directory and compact table of each program, sorted by symbols and states. In that file an asterisk denotes ordinary table application and a power of $q$ denotes iteration. Each directory includes the compact table, a numerical table and a certificate. Physical A maps to state 1 and Z to the external halt state 0. [Five programs](multicolor/proof.zh-CN.md) use an earlier recursive encoding, while 56 use the ordered stack. The [partial implementations and alternative tests](alternatives/) are outside the count.

From this directory run Python 3.10+ with assertions enabled. Only the standard library is required.

~~~sh
python -B verify.py
~~~

For an additional step-by-step replay from blank tape, compile the simulator with a C++17 compiler.

~~~sh
c++ -O3 -std=c++17 ordered/direct.cpp -o direct
python -B verify.py --replay ./direct
~~~

The replay covers 6,046,481,823 transitions and checks 167 complete configurations across the 56 ordered programs. The solo program has a separate preparation state at width 6 checked in Python. The other two checkpoints are included in the C++ replay. Finite tests check implementations and examples. The linked proofs provide the arguments for arbitrary widths.
