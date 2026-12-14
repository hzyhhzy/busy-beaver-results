# 忙碌海狸下界 · [English](README.md)

| 下界 | 转移表 | 构造与证明 |
| --- | --- | --- |
| $BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255)$ | [208 态表](bb208/machine.tm) | [构造](bb208/README.zh-CN.md) · [Lean 证明](bb208/lean/README.zh-CN.md) |
| $BB(65)>F_{\lim(\mathrm{BMS})}(7)$ | [65 态表](bb64-65/BMS-65-x7.tm) | [BMS 图灵机与证明](bb64-65/README.zh-CN.md) · [按状态数列出的下界](bb68/README.zh-CN.md) |
| $BB(64)>F_{\lim(\mathrm{BMS})}(6)$ | [64 态表](bb64-65/BMS-64-x6.tm) | [BMS 图灵机与证明](bb64-65/README.zh-CN.md) · [按状态数列出的下界](bb68/README.zh-CN.md) |
| $BB(43)>F_{\mathrm{BO}}(8)$ | [43 态表](bb43/transitions.txt) | [BO 图灵机](bb43/README.zh-CN.md) |
| $BB(30)>F_{\varphi_4(0)}(5)$ | [30 态表](bb24-27-30/lprss-30.tm) | [LPrSS 图灵机](bb24-27-30/README.zh-CN.md) |
| $BB(27)>F_{\varphi_3(0)}(5)$ | [27 态表](bb24-27-30/lprss-27.tm) | [LPrSS 图灵机](bb24-27-30/README.zh-CN.md) |
| $BB(24)>F_{\zeta_0}(5)$ | [24 态表](bb24-27-30/lprss-24.bbchallenge.txt) | [LPrSS 图灵机](bb24-27-30/README.zh-CN.md) |
| $BB(21)>F_{\varepsilon_0}(F_{\varepsilon_0}(10\uparrow\uparrow(10\uparrow\uparrow8)))$ | [21 态表](bb21/relay-21.bbchallenge.txt) | [重启两次的森林图灵机](bb21/README.zh-CN.md) |
| $BB(20)>F_\alpha(F_\beta(F_\gamma(100)))$ | [20 态表](bb20/root-20.bbchallenge.txt) | [森林图灵机](bb20/README.zh-CN.md) · [加强下界](bb20/bounds.zh-CN.md) · [比 Champions 第 12390 版多运行约 12.82%](bb20/runtime.zh-CN.md) |
| 在 I3 下，$BB(25)>q(6,3)$ | [25 态表](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/transitions.txt) | [Laver 表第 6 行](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/proof.zh-CN.md) |
| 在 I3 下，$BB(26)>q(17,5)$ | [26 态表](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/transitions.txt) | [Laver 表第 17 行](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/proof.zh-CN.md) |

$BB(208)$ 的下界不依赖大基数公理。这里 $Z_\omega$ 是各有限阶算术的并，$\mathrm{PTO}$ 表示证明论序数。后继层取 $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$。Lean 验证了空带运行、255 次迭代与 $Z_\omega$ 可证良序的嵌入。序型上界见[纸面证明](bb208/hierarchy.zh-CN.md)。[主定理](bb208/lean/BB208.lean) · [有限核验](bb208/verify.py)

$BB(20)$ 一行的三个下标取自第 200 轮的前三棵树。仓库原版、Champions 第 12390 版和本仓库新版均满足这条下界。

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad \beta=\omega^{\omega^{\omega+2}+1},\qquad \gamma=\omega^{\omega^2+1}.
$$

## JavaScript 大数高尔夫

[82 字节程序](js-golf/bms-7.golf.js) 的返回值超过 $F_{\lim(\mathrm{BMS})}(7)$，[87 字节程序](js-golf/bms-100.golf.js) 的返回值超过 $F_{\lim(\mathrm{BMS})}(100)$。[全部程序、证明与有界核验](js-golf/README.zh-CN.md)
