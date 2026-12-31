# Busy Beaver results · [中文版](README.zh-CN.md)

| Lower bound | Transition table | Construction and proof |
| --- | --- | --- |
| $BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255)$ | [208-state table](bb208/machine.tm) | [Construction](bb208/README.md) · [Lean proof](bb208/lean/README.md) |
| Under I0, $BB(168)>G_9(N)$ | [168-state table](bb168/machine.tm) | [Branching Laver Table Yarn](bb168/README.md) · [Finite checks](bb168/verify.py) |
| $BB(65)>F_{\lim(\mathrm{BMS})}(7)$ | [65-state table](bb64-65/BMS-65-x7.tm) | [BMS machine and proof](bb64-65/README.md) · [Bounds by state count](bb68/README.md) |
| $BB(64)>F_{\lim(\mathrm{BMS})}(6)$ | [64-state table](bb64-65/BMS-64-x6.tm) | [BMS machine and proof](bb64-65/README.md) · [Bounds by state count](bb68/README.md) |
| $BB(43)>F_{\mathrm{BO}}(8)$ | [43-state table](bb43/transitions.txt) | [BO machine](bb43/README.md) |
| $BB(30)>F_{\varphi_4(0)}(5)$ | [30-state table](bb24-27-30/lprss-30.tm) | [LPrSS machine](bb24-27-30/README.md) |
| $BB(27)>F_{\varphi_3(0)}(5)$ | [27-state table](bb24-27-30/lprss-27.tm) | [LPrSS machine](bb24-27-30/README.md) |
| $BB(24)>F_{\zeta_0}(5)$ | [24-state table](bb24-27-30/lprss-24.bbchallenge.txt) | [LPrSS machine](bb24-27-30/README.md) |
| $BB(21)>F_{\varepsilon_0}(F_{\varepsilon_0}(10\uparrow\uparrow(10\uparrow\uparrow8)))$ | [21-state table](bb21/relay-21.bbchallenge.txt) | [Forest machine with two restarts](bb21/README.md) |
| $BB(20)>f_{\omega\uparrow\uparrow 7}(10^7)$ | [Parity20](bb13-20/parity/parity20.txt) | [Forest with parity scans](bb13-20/intervals.zh-CN.md) |
| $BB(19)>f_{\omega\uparrow\uparrow 5}(6)$ | [Column19](bb13-20/records/column19.txt) | [Five columns](bb13-20/records/columns.zh-CN.md) |
| $BB(18)>f_{\omega\uparrow\uparrow 4}(10^{10})$ | [Column18](bb13-20/records/column18.txt) | [Five columns](bb13-20/records/columns.zh-CN.md) |
| $BB(17)>f_{\omega^{\omega^{13}}}(10^{10})$ | [Column17](bb13-20/records/column17.txt) | [Three columns](bb13-20/records/columns.zh-CN.md) |
| $BB(16)>f_{\omega^{\omega^9}\cdot 2}^{2}(10^{16})$ | [Boreal16](bb13-20/fir/boreal16.txt) | [Longer three-column seed](bb13-20/fir/bounds.zh-CN.md) |
| $BB(15)>f_{\omega^{\omega^2}}(10^{12})$ | [Dawn15](bb13-20/worm/dawn15.txt) | [Three-column worm](bb13-20/worm/dawn_bounds.zh-CN.md) |
| $BB(14)>f_{\omega+4}(8)$ | [Delay14](bb13-20/records/delay14.txt) | [Two extra steps per matching block](bb13-20/records/nine14.zh-CN.md) |
| $BB(13)>f_{\omega+3}(21)$ | [Stack13](bb13-20/records/stack13.txt) | [21 rounds, up from 19](bb13-20/records/stack13.zh-CN.md) |
| Under I3, $BB(25)>q(6,3)$ | [25-state table](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/transitions.txt) | [Row 6 of the Laver tables](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/proof.md) |
| Under I3, $BB(26)>q(17,5)$ | [26-state table](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/transitions.txt) | [Row 17 of the Laver tables](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/proof.md) |

The $BB(208)$ bound uses no large cardinal axiom. $Z_\omega$ is the union of arithmetic at all finite orders, and $\mathrm{PTO}$ denotes the proof-theoretic ordinal. At successors use $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$. Lean verifies the blank-tape computation, the 255 iterations and the embedding of $Z_\omega$-provable well-orders. [The paper](bb208/hierarchy.md) supplies the ordinal upper bound. [Main theorems](bb208/lean/BB208.lean) · [Finite checks](bb208/verify.py)

The [168-state machine](bb168/README.md) uses [BLTY](https://github.com/hzyhhzy/laver-table-results/tree/main/blty). Put $G_0(x)=\mathrm{BLTY}_3(x)-2$, $G_{i+1}(x)=G_i^{[x]}(x)$ and $N=\lfloor(\mathrm{BLTY}_5(1)-2)/2\rfloor$. I0 suffices for the bound. Over PA, totality of the base function $G_0$ implies uniform $\Sigma^0_1$ reflection for $\mathrm{ZFC}+I1$.

The [13–20 state comparisons](bb13-20/README.md) give eight binary machines, proofs and [finite checks](bb13-20/verify.py). Each runs longer on the blank tape than the [corresponding machine](bb13-20/records/wiki.txt) in [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) revision 13076. The 14-state improvement preserves the final tape. These eight rows use the [Wiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) convention of $n$ iterations for $f$. $\omega\uparrow\uparrow k$ is a right-associated tower of $k$ copies of $\omega$. See [conversion and runtime intervals](bb13-20/intervals.zh-CN.md). The [12-state note](bb13-20/records/eight12.zh-CN.md) analyzes the reference only.

The earlier [root-20](bb20/README.md) retains its [transition table](bb20/root-20.bbchallenge.txt), [sharper bound](bb20/bounds.zh-CN.md) and [runtime comparison with Champions revision 12390](bb20/runtime.md). Its runtime exceeds that version by about 12.82%. The original machine, revision 12390 and root-20 share this bound. The three indices in the expression $F_\alpha(F_\beta(F_\gamma(100)))$ come from the first three trees at round 200.

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad \beta=\omega^{\omega^{\omega+2}+1},\qquad \gamma=\omega^{\omega^2+1}.
$$

## Binary candidates with 107, 108 and 112 states

[KScan (107)](bb107-108-112/kscan107/machine.tm), [Spool (108)](bb107-108-112/spool108/machine.tm) and [Sentinel (112)](bb107-108-112/sentinel112/machine.tm) explore how the choice of row and the cell copied after each scan affect a single blank-tape run. The [candidate archive](bb107-108-112/README.md) includes the tables, Python checks and partial arguments toward a comparison with programs whose halting has a short proof in ZFC + I1. That comparison remains open.

## Laver-table bounds with 3–10 symbols

Under I3, the smallest blank-tape programs in this collection exceeding the index of $J_{13}(\gamma_{16})$ use **9, 7, 5, 5, 4, 4, 3, 3 states** for 3 through 10 symbols. Requiring a proved endpoint at least $q(5)$ gives **11, 8, 6, 5, 4, 4, 4, 3 states**. The relative strength of the two 7-state, 4-symbol programs remains open.

Under I3, the 5-state 6-symbol and 4-state 7-symbol machines first succeed at the same table order. The 3-state 10-symbol machine first succeeds at a higher order, followed by the 4-state 8-symbol machine. [All four orders lie strictly between $q(16)$ and $q(17)$](multicolor-laver/ordered/q16-q17.zh-CN.md).

[Endpoints, proofs and machines](multicolor-laver/README.md) · [All 61 multicolor programs](multicolor-laver/machines.tsv) · [Triple-width criterion](multicolor-laver/ordered/triple-criterion.zh-CN.md) · [Finite checks](multicolor-laver/verify.py)

## Machines with 3–10 symbols

[Constructions and reproduction](multicolor-e0/README.md) · **[All 25 comparisons and credits](multicolor-e0/records.zh-CN.md)** · [Tables and formulas](multicolor-e0/records.tsv) · [Runtime bounds](multicolor-e0/bounds.zh-CN.md)

Relative to [Champions revision 13111](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13111), thirteen rows replace the listed table, three fill gaps, and 9×3 and 4×5 change one transition each. These comparisons concern the published lower bounds. The proofs await independent review.

| Blank-tape lower bound | Machine | Proof |
| --- | --- | --- |
| $BB(9,3)>f_{\omega^2}(f_4(10^{24}))$ | [Return9x3](multicolor-e0/Return9x3.txt) | [One changed transition](multicolor-e0/nine.zh-CN.md) |
| $BB(10,3)>f_{\omega^{\omega^2}}(10^{24})$ | [Deep10x3](multicolor-e0/Deep10x3.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(11,3)>f_{\omega^{\omega^4+2}+\omega^{\omega^3+1}+1}(10^{24})$ | [Column11x3](multicolor-e0/Column11x3.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(12,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^2+1}}}}}}}}(10^{24})$ | [Tri12x3](multicolor-e0/Tri12x3.txt) | [Earlier table, stronger bound](multicolor-e0/forest.zh-CN.md) |
| $BB(13,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega+1}}}}}}}}}}(10^{24})$ | [Tri13x3](multicolor-e0/Tri13x3.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |
| $BB(6,4)>f_{\omega^{11}}(10^{24})$ | [Column6x4](multicolor-e0/Column6x4.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | [Carry7x4](multicolor-e0/Carry7x4.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |
| $BB(8,4)>f_{\omega\uparrow\uparrow 59}(10^{24})$ | [Carry8x4](multicolor-e0/Carry8x4.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |
| $BB(4,5)>f_{\omega+5}^{14}(f_{\omega+4}^{13}(10^{24}))$ | [Delay4x5](multicolor-e0/Delay4x5.txt) | [One changed transition](multicolor-e0/four-five.zh-CN.md) |
| $BB(5,5)>f_{\omega^{12}+\omega}(10^{24})$ | [Column5x5](multicolor-e0/Column5x5.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(4,6)>f_{\omega^{18}+\omega^3+1}(10^{24})$ | [Gap4x6](multicolor-e0/Gap4x6.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(3,7)>f_{\omega^2}^{23}(10^{24})$ | [Tail3x7](multicolor-e0/Tail3x7.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(4,7)>f_{\omega\uparrow\uparrow 5}(10^{24})$ | [Forest4x7](multicolor-e0/Forest4x7.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |
| $BB(3,8)>f_{\omega^{12}+\omega^6}(10^{24})$ | [Swing3x8](multicolor-e0/Swing3x8.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(4,8)>f_{\omega\uparrow\uparrow 13}(10^{24})$ | [Forest4x8](multicolor-e0/Forest4x8.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |
| $BB(3,9)>f_{\omega^{\omega^2}+1}(f_{\omega^{\omega^2}}(10^{24}))$ | [Join3x9](multicolor-e0/Join3x9.txt) | [Columns](multicolor-e0/columns.zh-CN.md) |
| $BB(4,9)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | [Forest4x9](multicolor-e0/Forest4x9.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |
| $BB(3,10)>f_{\omega\uparrow\uparrow 23}(10^{24})$ | [Long3x10](multicolor-e0/Long3x10.txt) | [Forest](multicolor-e0/forest.zh-CN.md) |

The earlier [Tri12 and Quad7](multicolor/README.md) remain available. Tri12 has a stronger proof, and Carry7x4 runs longer than Quad7. The 9×3 and 4×5 machines are variants of tables by ctpoyo and GPT 6.3 Astra. They add two steps per H0 and four steps in total, respectively. The bounds also hold for the originals. See [alternate starts](multicolor-e0/starts.zh-CN.md).

### Stronger bounds for seven existing machines

The 2×8 and 2×9 machines are credited to ctpoyo and GPT Astra. The other five are credited to ctpoyo and GPT 6.3 Astra.

| Blank-tape lower bound | Machine | Proof |
| --- | --- | --- |
| $BB(7,3)>f_{\omega+2}(f_{\omega+1}(f_{\omega}(f_5^4(10^{24}))))$ | [Wiki7x3](multicolor-e0/Wiki7x3.txt) | [Recurrence](multicolor-e0/seven.zh-CN.md) |
| $BB(8,3)>f_{\omega\cdot 2+1}(f_7(10^{24}))$ | [Wiki8x3](multicolor-e0/Wiki8x3.txt) | [Recurrence](multicolor-e0/eight.zh-CN.md) |
| $BB(5,4)>f_{\omega\cdot 2}(f_{\omega+1}(f_8^4(10^{24})))$ | [Wiki5x4](multicolor-e0/Wiki5x4.txt) | [Recurrence](multicolor-e0/five-four.zh-CN.md) |
| $BB(3,6)>f_{\omega+1}^{(2\uparrow\uparrow 65537)+1}(2^{(2\uparrow\uparrow 65537)-1}-3)$ | [Wiki3x6](multicolor-e0/Wiki3x6.txt) | [Recurrence](multicolor-e0/three-six.zh-CN.md) |
| $BB(2,8)>f_{\omega}(3\cdot(2\uparrow^5 4)/2+2)$ | [Wiki2x8](multicolor-e0/Wiki2x8.txt) | [Recurrence](multicolor-e0/two-eight.zh-CN.md) |
| $BB(2,9)>f_{\omega+1}(3\uparrow^4 6)$ | [Wiki2x9](multicolor-e0/Wiki2x9.txt) | [Recurrence](multicolor-e0/two-state.zh-CN.md) |
| $BB(2,10)>f_{\omega+1}^{2}(3\uparrow^4 6)$ | [Wiki2x10](multicolor-e0/Wiki2x10.txt) | [Recurrence](multicolor-e0/two-state.zh-CN.md) |

## JavaScript code golf

The [82-byte script](js-golf/bms-7.golf.js) returns an integer greater than $F_{\lim(\mathrm{BMS})}(7)$, and the [87-byte script](js-golf/bms-100.golf.js) exceeds $F_{\lim(\mathrm{BMS})}(100)$. [All programs, proofs and bounded checks](js-golf/README.md)
