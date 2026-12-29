# A 168-state Busy Beaver lower bound from BLTY · [中文版](README.zh-CN.md)

[Transition table](machine.tm) · [Integer rules](integer.py) · [Numerical proof](schedules.md) · [Machine proof](machine.md) · [Verifier](verify.py)

**Assuming I0**, the binary machine in this directory halts on the blank tape. Its running time gives

$$
\boxed{BB(168)>2^{3D_{14}(2)-5}>G_9(N)}.
$$

Write $B_j(x)=\mathrm{BLTY}_j(x)$ for [Branching Laver Table Yarn](https://github.com/hzyhhzy/laver-table-results/tree/main/blty). For positive integers $x$, put

$$
G_0(x)=B_3(x)-2,\qquad G_{i+1}(x)=G_i^{[x]}(x),\qquad
N=\left\lfloor\frac{B_5(1)-2}{2}\right\rfloor.
$$

The superscript in square brackets counts iterations. If $q(k)$ is the least order at which the first row of a Laver table has period $2^k$ and $Q(t)=q^{[t]}(5)$, the [numerical proof](schedules.md) gives $N\ge Q^{[Q(4)]}(Q(4))$.

The argument needs totality of BLTY, which follows from [the I0 upper bound](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/upper.md). Over PA, [totality of the base function](https://github.com/hzyhhzy/laver-table-results/tree/main/blty) $G_0$ implies uniform $\Sigma^0_1$ reflection for $\mathrm{ZFC}+I1$. Reflection concerns the uniform totality statement over all inputs. For any individual machine that halts, the finite run itself gives a proof of halting in PA.

## The search

For each order $s=x+1,x+2,\ldots$, use the ordinary binary Laver table of width $2^s$ with indices modulo $2^s$. Start with $y=2^x$ and a single cell $(1,j)$. While $y$ is positive and even, do one round.

1. Replace each $(a,e)$ with $e>0$ by $(a,e-1),(a,e)$. Keep every $(a,0)$. Make all replacements simultaneously.
2. Scan left to right. At the current entry $(a,e)$ compute $r=a\star((a\star a)-1)$. Replace $y$ by $r\star y$ and every row $u$ from this entry to the end by $r\star u$. Use the new entries for the rest of the scan.
3. Divide $y$ by two once.

An odd $y$ wins, and zero loses. The first winning order is $B_j(x)$. For $D_j(x)$ omit the split in the first round alone. The machine uses $D_{14}(2)$. After each scan it has already written the children for the next one.

[The tape proof](machine.md) shows why it is safe to try widths $8,16,24,\ldots$ by adding eight even though the Laver tables have dyadic widths. Each extra trial loses by comparison with the next dyadic table. Two full unary copies of the width in each trial give the time bound.

## Files and checks

[The table](machine.tm) has 168 working states on one doubly infinite binary tape. Start in state 0 scanning a zero, with zeros everywhere. Each line lists the state and its actions on 0 and 1 in order. For instance, `1R17` writes 1, moves right and enters state 17. The single `1RH` exit counts as one step. The halting state is separate.

From the repository root, run `python -B bb168/verify.py` using Python 3 with assertions enabled. Only the standard library is required. The verifier checks the following reduction of the 248-state [partial source](source.txt). Dashes denote cases excluded by the [tape invariants](machine.md).

1. **Two local rewrites.** For the old controller, start with seven blank bits centered at the head. Close the set of state and window pairs under each defined move, allowing both bits at the newly exposed boundary. Induction includes every actual window. At each changed edge in [edits.json](edits.json), run the old and new rules locally for up to 20 steps, stopping before reading outside this window. Discard a window only if the old trace forces an undefined move, impossible by the previous stage. Otherwise the checker finds two positive times at which the state, displacement and seven bits agree. The entire tapes then agree, since neither computation wrote outside the window. Unchanged edges agree after one step. Repeated meetings transfer halting to each new controller. The ratios of old to new steps between meetings are at most $3/2$ and $1$ respectively. The verifier also checks their product is at most $2$.
2. **Specialization.** When an incoming transition always exposes the same next bit, the successor needs only that branch. Its action there agrees exactly, including any further specialized successor. Induction gives one-for-one steps. This uses 40 specialized labels.
3. **State identification.** The verifier checks every specified transition of the 275 remaining labels against their [map](quotient.txt) to the 168 numbered states. Changing the final write from 0 to 1 leaves the halting time unchanged.

The checks include 40 small dyadic comparisons of the two integer algorithms, three initial widths, 100 reversed products, 112 cell updates, eight halving paths, 20 scan endings and the 31-unit tag writer. The numbered table and the specialized source run in lockstep on blank tape through the first three trial entrances.

| Width | Steps before first scan |
| --- | ---: |
| 8 | 2,313 |
| 16 | 23,358 |
| 24 | 298,435 |

These are finite checks. The two proofs above handle arbitrary widths and the numerical lower bound. No minimal state count is claimed.
