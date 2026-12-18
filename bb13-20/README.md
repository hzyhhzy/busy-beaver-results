# Binary Busy Beaver bounds for 13–20 states · [中文版](README.zh-CN.md)

Each of the eight machines below halts on the blank tape and runs longer than the corresponding two-symbol machine in [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs), revision 13076. The [nine reference strings](records/wiki.txt) were checked on 18 December 2026. For 12 states we give an [analysis of the reference machine](records/eight12.zh-CN.md) only. The 14-state improvement is in runtime alone.

These are pairwise comparisons of concrete machines. The proofs are mathematical arguments with finite checks. They have not undergone independent review or proof-assistant verification.

## Machines

Start in A at position 0 on a two-way infinite all-zero tape. Each row lists the actions on 0 and 1 in order. The machine name links to its BBChallenge string with a separate halt state Z. The numbered table starts at 0 and uses H for halt. Count the final transition in the runtime $T$. Each row asserts $BB(n)\ge T>B$.

| States | Machine | Runtime lower bound $B$ | Proof in Chinese |
| ---: | --- | --- | --- |
| 13 | [Stack13](records/stack13.txt) · [tm](records/stack13.tm) | $f_{\omega+3}(21)$ | [21 rounds, up from 19](records/stack13.zh-CN.md) |
| 14 | [Delay14](records/delay14.txt) · [tm](records/delay14.tm) | $f_{\omega+4}(8)$ | [Two extra steps per matching block](records/nine14.zh-CN.md) |
| 15 | [Dawn15](worm/dawn15.txt) · [tm](worm/dawn15.tm) | $f_{\omega^{\omega^2}}(10^{12})$ | [Three-column worm](worm/dawn_bounds.zh-CN.md) |
| 16 | [Boreal16](fir/boreal16.txt) · [tm](fir/boreal16.tm) | $f_{\omega^{\omega^9}\cdot 2}^{2}(10^{16})$ | [Longer three-column seed](fir/bounds.zh-CN.md) |
| 17 | [Column17](records/column17.txt) · [tm](records/column17.tm) | $f_{\omega^{\omega^{13}}}(10^{10})$ | [Three columns](records/columns.zh-CN.md) |
| 18 | [Column18](records/column18.txt) · [tm](records/column18.tm) | $f_{\omega\uparrow\uparrow 4}(10^{10})$ | [Five columns](records/columns.zh-CN.md) |
| 19 | [Column19](records/column19.txt) · [tm](records/column19.tm) | $f_{\omega\uparrow\uparrow 5}(6)$ | [Five columns](records/columns.zh-CN.md) |
| 20 | [Parity20](parity/parity20.txt) · [tm](parity/parity20.tm) | $f_{\omega\uparrow\uparrow 7}(10^7)$ | [Forest with parity scans](intervals.zh-CN.md) |

We use the [BusyBeaverWiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) convention for $f$, with $n$ iterations at successors and $\omega[n]=n$. The notation $\omega\uparrow\uparrow k$ means a right-associated tower of $k$ copies of $\omega$. None of the eight rows depends on the starting term of the fundamental sequence for $\varepsilon_0$. The proofs use $F$ with $n+1$ iterations and $\omega[n]=n+1$. See [conversion and runtime intervals](intervals.zh-CN.md), section 7.

## Evidence for the comparisons

- **13 states.** [Stack13](records/stack13.zh-CN.md) changes two transitions and the start state of M13_19 in the proof labelling. The reference halts in round 19 before $F_{\omega+2}^{20}(10^6)$ steps. Stack13 halts in round 21 with more than $F_{\omega+2}^{21}(10^{12})$ ones. The derivation reconstructs both trajectories and checks all 19 published residues.
- **14 states.** [Delay14](records/delay14.zh-CN.md) replaces each consecutive E0, F1 block of the reference by four steps in place of two. The two computations agree at block boundaries and halt with identical head position and tape. The [nine-stage analysis](records/nine14.zh-CN.md) bounds the extra steps alone by more than the value in the table.
- **15 states.** In order of strictly increasing runtime the machines are W2, [Delay15](clock/README.zh-CN.md), [Ladder15](ladder/README.zh-CN.md) and [Dawn15](worm/dawn.zh-CN.md). The last inequality follows from the upper bound for Ladder15 and the [lower bound for Dawn15](worm/dawn_bounds.zh-CN.md).
- **16–19 states.** The [reference runtime bounds](records/reference.zh-CN.md) all fall below the bound for Dawn15. [Boreal16](fir/README.zh-CN.md) and the [three Column machines](records/columns.zh-CN.md) have successively larger [runtime intervals](intervals.zh-CN.md). The comparison for 16 and 17 uses a published congruence modulo 9 from maxilism's G45 proof. The local checks do not rebuild that Coq development.
- **20 states.** The reference string matches [root-20](../bb20/README.md). [Parity20](parity/README.zh-CN.md) has a tree of depth eight after round 100. The [runtime intervals](intervals.zh-CN.md) place Parity20, Column18, Column19 and Cap19 above the [root-20 upper bound](../bb20/upper.zh-CN.md).

## Fixed values and a diagonal family

The bounds for 17–20 states hold with either $f$ or $F$. At the displayed input for 17 states, increasing the exponent 13 by one exceeds the runtime. For 18 and 20 states the tower heights are maximal for inputs of at least 4, though the inputs can grow. For 19 states at height five the largest input is 7 for $f$ and 6 for $F$, so the table uses 6. See the [runtime intervals](intervals.zh-CN.md) and the [uniform three-column bound](fir/lanes.zh-CN.md).

Using the [proof convention for $F$](forest.zh-CN.md), a separate question asks for one fixed transition table with inputs of linear length and runtime $T(n)>F_{\varepsilon_0}(n)$ for every $n\ge4$.

| Machine | Preset input | Blank tape |
| --- | --- | --- |
| [15-state interpreter](unary/short.zh-CN.md) | Length $4834+4n$, with a repeated 0111 block | Runs forever from A |
| [Cap18](cap/sparse.zh-CN.md) | Ones only at $0,2n+128,2n+130$ | Halts within 62 steps from each working state |
| [Cap19](cap/family.zh-CN.md) | $(10)^{n+64}$, F on the penultimate zero | [Separate blank-tape bound](cap/README.zh-CN.md), below Column19 |

[Counter12](records/counter12.zh-CN.md) exceeds $F_{\omega+3}(n)$ on its prescribed inputs. All preset inputs are excluded from the blank-tape comparisons.

## Verification

Run the [verification script](verify.py) from the repository root with Python 3.9 or later with assertions enabled. The checks use the standard library.

~~~text
python bb13-20/verify.py --tables
python bb13-20/verify.py
~~~

The first command checks the reference digest, the root-20 identity, both table formats and state coverage. Each machine visits every working state within 95 steps. The second command also checks startup traces, local transitions, residue sequences and numerical inequalities. The general halting and growth arguments are in the linked notes. Run individual commands in the notes from this directory. Only the optional searches and extended C++ replays require a compiler.
