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
| $BB(20)>F_\alpha(F_\beta(F_\gamma(100)))$ | [20-state table](bb20/root-20.bbchallenge.txt) | [Forest machine](bb20/README.md) · [Sharper bound](bb20/bounds.zh-CN.md) · [About 12.82% more steps than Champions revision 12390](bb20/runtime.md) |
| Under I3, $BB(25)>q(6,3)$ | [25-state table](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/transitions.txt) | [Row 6 of the Laver tables](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/proof.md) |
| Under I3, $BB(26)>q(17,5)$ | [26-state table](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/transitions.txt) | [Row 17 of the Laver tables](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/proof.md) |

The $BB(208)$ bound uses no large cardinal axiom. $Z_\omega$ is the union of arithmetic at all finite orders, and $\mathrm{PTO}$ denotes the proof-theoretic ordinal. At successors use $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$. Lean verifies the blank-tape computation, the 255 iterations and the embedding of $Z_\omega$-provable well-orders. [The paper](bb208/hierarchy.md) supplies the ordinal upper bound. [Main theorems](bb208/lean/BB208.lean) · [Finite checks](bb208/verify.py)

The three indices in the $BB(20)$ row come from the first three trees at round 200. This bound holds for the original repository machine, Champions revision 12390 and the current machine.

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad \beta=\omega^{\omega^{\omega+2}+1},\qquad \gamma=\omega^{\omega^2+1}.
$$

## JavaScript code golf

The [82-byte script](js-golf/bms-7.golf.js) returns an integer greater than $F_{\lim(\mathrm{BMS})}(7)$, and the [87-byte script](js-golf/bms-100.golf.js) exceeds $F_{\lim(\mathrm{BMS})}(100)$. [All programs, proofs and bounded checks](js-golf/README.md)
