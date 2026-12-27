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
| $BB(20)>f_{\omega\uparrow\uparrow 7}(10^7)$ | [Parity20](bb13-20/parity/parity20.txt) | [奇偶扫描森林机](bb13-20/intervals.zh-CN.md) |
| $BB(19)>f_{\omega\uparrow\uparrow 5}(6)$ | [Column19](bb13-20/records/column19.txt) | [五列机](bb13-20/records/columns.zh-CN.md) |
| $BB(18)>f_{\omega\uparrow\uparrow 4}(10^{10})$ | [Column18](bb13-20/records/column18.txt) | [五列机](bb13-20/records/columns.zh-CN.md) |
| $BB(17)>f_{\omega^{\omega^{13}}}(10^{10})$ | [Column17](bb13-20/records/column17.txt) | [三列机](bb13-20/records/columns.zh-CN.md) |
| $BB(16)>f_{\omega^{\omega^9}\cdot 2}^{2}(10^{16})$ | [Boreal16](bb13-20/fir/boreal16.txt) | [三列机的长初始串](bb13-20/fir/bounds.zh-CN.md) |
| $BB(15)>f_{\omega^{\omega^2}}(10^{12})$ | [Dawn15](bb13-20/worm/dawn15.txt) | [三列虫游戏](bb13-20/worm/dawn_bounds.zh-CN.md) |
| $BB(14)>f_{\omega\cdot3}(100)$ | [Chime14](bb7-14/machines/Chime14.txt) | [两段递归](bb7-14/README.zh-CN.md) |
| $BB(13)>f_{\omega\cdot2+2}(4)$ | [Cord13](bb7-14/machines/Cord13.txt) | [四批调用](bb7-14/README.zh-CN.md) |
| $BB(12)>f_{\omega\cdot2+1}(6)$ | [Thread12](bb7-14/machines/Thread12.txt) | [六次重启](bb7-14/README.zh-CN.md) |
| $BB(11)>f_{\omega+2}^{2}(f_{\omega+1}(f_\omega(5)))$ | [Ember-G](bb7-14/machines/Ember-G.txt) · [Ember-J](bb7-14/machines/Ember-J.txt) | [三相扫描](bb7-14/README.zh-CN.md) |
| $BB(10)>f_{\omega+1}^{8}(362)$ | [X-0RD](bb7-14/machines/X-0RD.txt) | [递归分支](bb7-14/README.zh-CN.md) |
| 在 I3 下，$BB(25)>q(6,3)$ | [25 态表](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/transitions.txt) | [Laver 表第 6 行](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/proof.zh-CN.md) |
| 在 I3 下，$BB(26)>q(17,5)$ | [26 态表](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/transitions.txt) | [Laver 表第 17 行](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/proof.zh-CN.md) |

$BB(208)$ 的下界不依赖大基数公理。这里 $Z_\omega$ 是各有限阶算术的并，$\mathrm{PTO}$ 表示证明论序数。后继层取 $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$。Lean 验证了空带运行、255 次迭代与 $Z_\omega$ 可证良序的嵌入。序型上界见[纸面证明](bb208/hierarchy.zh-CN.md)。[主定理](bb208/lean/BB208.lean) · [有限核验](bb208/verify.py)

新一轮[七至十四态比较](bb7-14/README.zh-CN.md)给出十至十四态的新机表和 Coq 复核方法。表中使用较短的下界。原有的 Stack13 和 Delay14 保留在以下历史记录中。

[13 至 20 态的逐机比较](bb13-20/README.zh-CN.md)给出八张二色机表、证明和[有限核验](bb13-20/verify.py)。它们从空白带出发的步数逐档超过 [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) 第 13076 版的[对应机表](bb13-20/records/wiki.txt)。14 态的末带保持不变。这八行的小写 $f$ 用 [Wiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) 的 $n$ 次迭代约定。$\omega\uparrow\uparrow k$ 表示 $k$ 个 $\omega$ 的右结合幂塔。详见[换算与时间区间](bb13-20/intervals.zh-CN.md)。[12 态](bb13-20/records/eight12.zh-CN.md)只复核原机。

此前的 [root-20](bb20/README.zh-CN.md) 仍保留其[转移表](bb20/root-20.bbchallenge.txt)、[加强下界](bb20/bounds.zh-CN.md)与[相对 Champions 第 12390 版约 12.82% 的步数增幅](bb20/runtime.zh-CN.md)。仓库原版、Champions 第 12390 版和 root-20 都满足这一界。下界 $F_\alpha(F_\beta(F_\gamma(100)))$ 的三个下标取自第 200 轮的前三棵树。

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad \beta=\omega^{\omega^{\omega+2}+1},\qquad \gamma=\omega^{\omega^2+1}.
$$

## 三色与四色图灵机

| 下界 | 转移表 | 证明与复核 |
| --- | --- | --- |
| $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ | [Tri12](multicolor/tri/tri12.txt) | [变长括号编码](multicolor/tri/README.zh-CN.md) · [复核](multicolor/tri/verify.py) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 9}(10^{24})$ | [Quad7](multicolor/quad/quad7.txt) | [单格括号编码](multicolor/quad/README.zh-CN.md) · [复核](multicolor/quad/verify.py) |

[与 Champions 已公布下界的比较及复现方法](multicolor/README.zh-CN.md)

## JavaScript 大数高尔夫

[82 字节程序](js-golf/bms-7.golf.js) 的返回值超过 $F_{\lim(\mathrm{BMS})}(7)$，[87 字节程序](js-golf/bms-100.golf.js) 的返回值超过 $F_{\lim(\mathrm{BMS})}(100)$。[全部程序、证明与有界核验](js-golf/README.zh-CN.md)
