# Busy Beaver lower bounds with 3–10 symbols · [中文版](README.zh-CN.md)

[Before and after, with original credits](records.zh-CN.md) · [All tables and formulas](records.tsv) · [MediaWiki draft](records.mediawiki) · [Proof of growth](growth.zh-CN.md) · [Runtime comparisons](bounds.zh-CN.md) · [Search](search/README.md)

The 25 rows below are proposed updates to [Champions revision 13111](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13111). Thirteen replace the listed table, three fill gaps, two change one transition each, and seven improve the bound for an unchanged table. The comparison is with the **published lower bounds**. A strict comparison of the running times requires a separate argument. The mathematical proofs and the finite checks await independent review.

Every machine starts in state A on an all-zero two-way tape. The first argument counts working states, the second includes the blank symbol, and the runtime includes the halting step. The [Wiki hierarchy](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) iterates the predecessor function $n$ times at argument $n$. Superscripts on functions mean composition. For instance $f_{\omega^2}^{23}(10^{24})$ applies $f_{\omega^2}$ 23 times. The ordinal tower $\omega\uparrow\uparrow 5$ is $\omega^{\omega^{\omega^{\omega^\omega}}}$.

## New tables for listed domains

| Lower bound | Transition table | Proof |
|---|---|---|
| $BB(10,3)>f_{\omega^{\omega^2}}(10^{24})$ | [Deep10x3](Deep10x3.txt) | [Columns](columns.zh-CN.md) |
| $BB(13,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega+1}}}}}}}}}}(10^{24})$ | [Tri13x3](Tri13x3.txt) | [Forest](forest.zh-CN.md) |
| $BB(6,4)>f_{\omega^{11}}(10^{24})$ | [Column6x4](Column6x4.txt) | [Columns](columns.zh-CN.md) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | [Carry7x4](Carry7x4.txt) | [Forest](forest.zh-CN.md) |
| $BB(8,4)>f_{\omega\uparrow\uparrow 59}(10^{24})$ | [Carry8x4](Carry8x4.txt) | [Forest](forest.zh-CN.md) |
| $BB(5,5)>f_{\omega^{12}+\omega}(10^{24})$ | [Column5x5](Column5x5.txt) | [Columns](columns.zh-CN.md) |
| $BB(4,6)>f_{\omega^{18}+\omega^3+1}(10^{24})$ | [Gap4x6](Gap4x6.txt) | [Columns](columns.zh-CN.md) |
| $BB(3,7)>f_{\omega^2}^{23}(10^{24})$ | [Tail3x7](Tail3x7.txt) | [Columns](columns.zh-CN.md) |
| $BB(4,7)>f_{\omega\uparrow\uparrow 5}(10^{24})$ | [Forest4x7](Forest4x7.txt) | [Forest](forest.zh-CN.md) |
| $BB(3,8)>f_{\omega^{12}+\omega^6}(10^{24})$ | [Swing3x8](Swing3x8.txt) | [Columns](columns.zh-CN.md) |
| $BB(4,8)>f_{\omega\uparrow\uparrow 13}(10^{24})$ | [Forest4x8](Forest4x8.txt) | [Forest](forest.zh-CN.md) |
| $BB(3,9)>f_{\omega^{\omega^2}+1}(f_{\omega^{\omega^2}}(10^{24}))$ | [Join3x9](Join3x9.txt) | [Columns](columns.zh-CN.md) |
| $BB(4,9)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | [Forest4x9](Forest4x9.txt) | [Forest](forest.zh-CN.md) |

## Domains without separate rows

| Lower bound | Transition table | Proof |
|---|---|---|
| $BB(11,3)>f_{\omega^{\omega^4+2}+\omega^{\omega^3+1}+1}(10^{24})$ | [Column11x3](Column11x3.txt) | [Columns](columns.zh-CN.md) |
| $BB(12,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^2+1}}}}}}}}(10^{24})$ | [Tri12x3](Tri12x3.txt) | [Forest](forest.zh-CN.md) |
| $BB(3,10)>f_{\omega\uparrow\uparrow 23}(10^{24})$ | [Long3x10](Long3x10.txt) | [Forest](forest.zh-CN.md) |

[Tri12](../multicolor/tri/README.zh-CN.md) is unchanged from the earlier repository. Retaining side branches strengthens the estimate. Shorter bounds for comparison are $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ and $BB(13,3)>f_{\omega\uparrow\uparrow 10}(10^{24})$.

## Two variants with one changed transition each

| Lower bound | Transition table | Proof |
|---|---|---|
| $BB(9,3)>f_{\omega^2}(f_4(10^{24}))$ | [Return9x3](Return9x3.txt) | [Recurrence](nine.zh-CN.md) |
| $BB(4,5)>f_{\omega+5}^{14}(f_{\omega+4}^{13}(10^{24}))$ | [Delay4x5](Delay4x5.txt) | [Recurrence](four-five.zh-CN.md) |

The 9×3 bound also holds for the [original 9×3 machine](Wiki9x3.txt) by ctpoyo and GPT 6.3 Astra. Changing H0 from 1LA to 0RD adds exactly two steps per use. The two tables share the same recurrence.

The [original 4×5 machine](Wiki4x5.txt) and the variant reach the same configuration at steps 74 and 78 respectively. Changing A4 from 2LC to 4LC adds exactly four steps. Both machines satisfy the displayed bound and halt on the same tape.

## Stronger proofs for existing machines

| Lower bound | Transition table | Proof |
|---|---|---|
| $BB(7,3)>f_{\omega+2}(f_{\omega+1}(f_{\omega}(f_5^4(10^{24}))))$ | [Wiki7x3](Wiki7x3.txt) | [Recurrence](seven.zh-CN.md) |
| $BB(8,3)>f_{\omega\cdot 2+1}(f_7(10^{24}))$ | [Wiki8x3](Wiki8x3.txt) | [Recurrence](eight.zh-CN.md) |
| $BB(5,4)>f_{\omega\cdot 2}(f_{\omega+1}(f_8^4(10^{24})))$ | [Wiki5x4](Wiki5x4.txt) | [Recurrence](five-four.zh-CN.md) |
| $BB(3,6)>f_{\omega+1}^{(2\uparrow\uparrow 65537)+1}(2^{(2\uparrow\uparrow 65537)-1}-3)$ | [Wiki3x6](Wiki3x6.txt) | [Recurrence](three-six.zh-CN.md) |
| $BB(2,8)>f_{\omega}(3\cdot(2\uparrow^5 4)/2+2)$ | [Wiki2x8](Wiki2x8.txt) | [Recurrence](two-eight.zh-CN.md) |
| $BB(2,9)>f_{\omega+1}(3\uparrow^4 6)$ | [Wiki2x9](Wiki2x9.txt) | [Recurrence](two-state.zh-CN.md) |
| $BB(2,10)>f_{\omega+1}^{2}(3\uparrow^4 6)$ | [Wiki2x10](Wiki2x10.txt) | [Recurrence](two-state.zh-CN.md) |

The original 2×8 and 2×9 tables are credited to ctpoyo and GPT Astra, the other five to ctpoyo and GPT 6.3 Astra. No transition changes in these seven rows. [Alternate starts](starts.zh-CN.md) add one step to 7×3 and two further steps to the modified 9×3.

## Construction and verification

The [column machines](columns.zh-CN.md) extend the [binary column construction](../bb13-20/records/columns.zh-CN.md). The [forest machines](forest.zh-CN.md) build on [Tri12 and Quad7](../multicolor/README.md). The 3×10 cleanup was also informed by the 5×6 table of ctpoyo and GPT 6.3 Astra. The improved 7×4 machine runs strictly longer than the earlier Quad7.

With a **supplied unary input**, fixed machines for 3 through 10 symbols use 11, 6, 5, 5, 4, 4, 3 and 3 working states respectively. For $n\ge2$ the [input generator](forest_input.py) places a chain of $n+3$ vertices on the tape. The runtime lies strictly between $F_{\varepsilon_0}(n)$ and $F_{\varepsilon_0}(n+1)$, with $n+1$ iterations for $F$ and $\varepsilon_0[n]=\omega\uparrow\uparrow n$. [Fixed column counts](family.py) give smaller machines for specified heights. These are upper bounds on the state counts sufficient for this task. Only blank-tape computations contribute to the tables above.

Run the following in this directory with Python 3.10 or later and assertions enabled. Only the standard library is required.

~~~text
python -B check.py
python -B forest_input.py 5 12
python -B family.py 5 4 10
~~~

[check.py](check.py) checks the records, local transitions, boot traces, ordinal calculations and reproducible searches. It does not run the machines to completion. The mathematical arguments are in Chinese. See the [guide](README.zh-CN.md) for individual commands and the distinction between the two hierarchy conventions.
