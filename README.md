# Busy Beaver results · [中文版](README.zh-CN.md)

| Lower bound | Transition table | Construction and proof |
| --- | --- | --- |
| $BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255)$ | [208-state table](bb208/machine.tm) | [Construction](bb208/README.md) · [Lean proof](bb208/lean/README.md) |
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
| $BB(14)>f_{\omega\cdot3}(100)$ | [Chime14](bb7-14/machines/Chime14.txt) | [Two-stage recursion](bb7-14/README.md) |
| $BB(13)>f_{\omega\cdot2+2}(4)$ | [Cord13](bb7-14/machines/Cord13.txt) | [Four batches](bb7-14/README.md) |
| $BB(12)>f_{\omega\cdot2+1}(6)$ | [Thread12](bb7-14/machines/Thread12.txt) | [Six restarts](bb7-14/README.md) |
| $BB(11)>f_{\omega+2}^{2}(f_{\omega+1}(f_\omega(5)))$ | [Ember-G](bb7-14/machines/Ember-G.txt) · [Ember-J](bb7-14/machines/Ember-J.txt) | [Three-phase scan](bb7-14/README.md) |
| $BB(10)>f_{\omega+1}^{8}(362)$ | [X-0RD](bb7-14/machines/X-0RD.txt) | [Recursive branch](bb7-14/README.md) |
| Under I3, $BB(25)>q(6,3)$ | [25-state table](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/transitions.txt) | [Row 6 of the Laver tables](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/proof.md) |
| Under I3, $BB(26)>q(17,5)$ | [26-state table](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/transitions.txt) | [Row 17 of the Laver tables](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/proof.md) |

The $BB(208)$ bound uses no large cardinal axiom. $Z_\omega$ is the union of arithmetic at all finite orders, and $\mathrm{PTO}$ denotes the proof-theoretic ordinal. At successors use $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$. Lean verifies the blank-tape computation, the 255 iterations and the embedding of $Z_\omega$-provable well-orders. [The paper](bb208/hierarchy.md) supplies the ordinal upper bound. [Main theorems](bb208/lean/BB208.lean) · [Finite checks](bb208/verify.py)

The [7–14 state comparison](bb7-14/README.md) includes the new 10–14 state tables and Coq replay instructions. The index gives simplified bounds. The earlier Stack13 and Delay14 remain available below.

The [13–20 state comparisons](bb13-20/README.md) give eight binary machines, proofs and [finite checks](bb13-20/verify.py). Each runs longer on the blank tape than the [corresponding machine](bb13-20/records/wiki.txt) in [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) revision 13076. The 14-state improvement preserves the final tape. These eight rows use the [Wiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) convention of $n$ iterations for $f$. $\omega\uparrow\uparrow k$ is a right-associated tower of $k$ copies of $\omega$. See [conversion and runtime intervals](bb13-20/intervals.zh-CN.md). The [12-state note](bb13-20/records/eight12.zh-CN.md) analyzes the reference only.

The earlier [root-20](bb20/README.md) retains its [transition table](bb20/root-20.bbchallenge.txt), [sharper bound](bb20/bounds.zh-CN.md) and [runtime comparison with Champions revision 12390](bb20/runtime.md). Its runtime exceeds that version by about 12.82%. The original machine, revision 12390 and root-20 share this bound. The three indices in the expression $F_\alpha(F_\beta(F_\gamma(100)))$ come from the first three trees at round 200.

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad \beta=\omega^{\omega^{\omega+2}+1},\qquad \gamma=\omega^{\omega^2+1}.
$$

## Three- and four-symbol machines

| Lower bound | Transition table | Proof and checks |
| --- | --- | --- |
| $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ | [Tri12](multicolor/tri/tri12.txt) | [Variable-length brackets](multicolor/tri/README.zh-CN.md) · [Checks](multicolor/tri/verify.py) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 9}(10^{24})$ | [Quad7](multicolor/quad/quad7.txt) | [Single-cell brackets](multicolor/quad/README.zh-CN.md) · [Checks](multicolor/quad/verify.py) |

[Comparison with published Champions bounds and reproduction instructions](multicolor/README.md)

## JavaScript code golf

The [82-byte script](js-golf/bms-7.golf.js) returns an integer greater than $F_{\lim(\mathrm{BMS})}(7)$, and the [87-byte script](js-golf/bms-100.golf.js) exceeds $F_{\lim(\mathrm{BMS})}(100)$. [All programs, proofs and bounded checks](js-golf/README.md)
