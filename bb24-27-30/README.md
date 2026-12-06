# Binary LPrSS machines with 24, 27 and 30 states · [中文版](README.zh-CN.md)

[Full proof in Chinese](README.zh-CN.md) · [Table generator and sequence rule](machine.py) · [Finite checks](verify.py)

Each machine starts in state 0 at position 0 on an all-zero, two-way infinite tape. It halts with more ones than the displayed bound. Since a step can write at most one new 1, every bound holds for both the maximum running time $BB(s)$ and the maximum output $\Sigma(s)$. The proofs do not require I3.

| Working states $s$ | Maximum parent-to-child height increase $d$ | Strict lower bound | Transition table |
| ---: | ---: | --- | --- |
| 24 | 2 | $F_{\varphi_2(0)}(5)=F_{\zeta_0}(5)$ | [Numbered](lprss-24.tm) · [BBChallenge](lprss-24.bbchallenge.txt) |
| 27 | 3 | $F_{\varphi_3(0)}(5)$ | [Numbered](lprss-27.tm) |
| 30 | 4 | $F_{\varphi_4(0)}(5)$ | [Numbered](lprss-30.tm) |

In particular,

$$
\boxed{BB(30)\ \ge\ \Sigma(30)\ >\ F_{\varphi_4(0)}(5).}
$$

The same argument also proves the bounds at input 4 separately. Section 8 of the [proof](README.zh-CN.md) gives a direct comparison with a full-block LPrSS descent. No minimality claim is made.

## Reading the tables

Each numbered row gives a state followed by the actions for reading 0 and 1. An action writes one bit, moves one cell left or right and enters the indicated state. H denotes the separate halt exit. In the 24-state BBChallenge string, A through X are working states and Z halts.

All three tables use the same 21 initial rows, up to two references to the last group of states. Each group of three additional states lets the machine match one more closing symbol when looking for a parent. The total is $18+3d$. After 110 steps each machine is in state 1 at position 0. The only ones are at positions $-11,-9,-7,-5,-3,-1,3,5$. This encodes the sequence $(0,d,2d,3d,4d,5d,6d)$ at width 8.

## How a round works

The sequence starts at zero. A final zero is deleted. For a positive final entry $x$, let $p$ be the last index with $a_p<x$. Write the sequence as $U B x$, where $B$ starts at $p$, and put $\Delta=x-a_p-1$. The machine retains a finite prefix of

$$
 U\,B\,(B+\Delta)\,(B+2\Delta)\,(B+3\Delta)\cdots
$$

with entrywise shifts. It can stop partway through the last copy. To implement this with a binary tape, encode each vertex by O and place $d+a_i-a_{i+1}$ copies of C between consecutive vertices. O at the last vertex is implicit. The O at index $i$ has position $(d+1)i-a_i$ in units of two tape cells.

A shift of a whole block leaves every internal difference unchanged. The first new entry is $x-1$, so only one extra C is needed at the join. The machine copies the encoded block verbatim. The first O beyond the old width defines the new width, and the vertices preceding that O form the new sequence. The machine finds $p$ by scanning left and attempting to match $d$ outstanding closes at each O. At vertex $i$ there are $d+a_i-x$ outstanding closes if all candidates to its right have matched. The first failure therefore selects exactly $p$.

## Why this gives the bounds

We use $\varphi_0(\alpha)=\omega^\alpha$ and the ordinary Veblen enumeration of common fixed points. The hierarchy has $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{\,x+1}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$. In particular $\varphi_d(0)[x]=\varphi_{d-1}^{\,x}(0)$ for $d=2,3,4$. Section 5 of the [proof](README.zh-CN.md) specifies the other fundamental sequences.

1. **Termination.** Give every non-root vertex its nearest earlier strictly smaller parent. The edge weight is the height difference. Removing a leaf of weight 1 creates sibling copies of its parent block. At weight $r>1$ each new copy instead attaches to the preceding copy's root with edge weight $r-1$. A Veblen valuation using natural sums within each weight class strictly decreases in both cases. A partial final block can only reduce the value further. Every previously seen prefix is eventually reached exactly, since a round removes at most one vertex in net length.
2. **Available width.** Each non-root round increases the width. Consuming a four-vertex tree after a sufficiently short prefix raises width $h$ to more than $h^3$ once $h\ge8192$. The first 400 rounds give the checkpoints below. Three applications of the finite width estimate in Section 4 then give at least 213,675 units of width while retaining the chain needed for the comparison.
3. **Simulation.** The proof tracks the remaining fast-growing function calls by an ordinal sum of powers of $\omega$. A separate expression takes one descent step per stack update. Its index is chosen using the size of the stack and its current argument. The size comparison in Section 5 handles redundant fixed-point expressions. Section 6 embeds the expression in the actual weighted forest and uses extra copies to provide enough width for the next update. This proves that the final width is at least $F_{\varphi_d(0)}(5)$. The halt routine leaves two more ones than the final width.

## Reproduction

Run these commands in this directory with Python 3.10 or later. No third-party packages are needed.

~~~text
python -B verify.py
python -B machine.py 4
~~~

The second command prints the 30-state table. Arguments 2 and 3 print the 24- and 27-state tables. The verifier compares every tape after each of the first 400 rounds with the independent sequence rule.

| States | Binary steps including startup | Vertices after 400 rounds | Width |
| ---: | ---: | ---: | ---: |
| 24 | 1,418,298 | 112 | 384 |
| 27 | 222,082 | 269 | 1,057 |
| 30 | 382,708 | 247 | 1,209 |

The verifier also checks 105 local actions on pairs of cells, 12,429 small one-round cases, the BBChallenge encoding and the finite inequalities used in the proof. The general descent and simulation arguments are on paper. The script stops at finite checkpoints and does not run the machines to completion.
