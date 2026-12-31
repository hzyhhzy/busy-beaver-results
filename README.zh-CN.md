# 忙碌海狸下界 · [English](README.md)

| 下界 | 转移表 | 构造与证明 |
| --- | --- | --- |
| $BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255)$ | [208 态表](bb208/machine.tm) | [构造](bb208/README.zh-CN.md) · [Lean 证明](bb208/lean/README.zh-CN.md) |
| 在 I0 下，$BB(168)>G_9(N)$ | [168 态表](bb168/machine.tm) | [分支 Laver Table Yarn](bb168/README.zh-CN.md) · [有限核验](bb168/verify.py) |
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
| $BB(14)>f_{\omega+4}(8)$ | [Delay14](bb13-20/records/delay14.txt) | [每次匹配多走两步](bb13-20/records/nine14.zh-CN.md) |
| $BB(13)>f_{\omega+3}(21)$ | [Stack13](bb13-20/records/stack13.txt) | [19 轮增至 21 轮](bb13-20/records/stack13.zh-CN.md) |
| 在 I3 下，$BB(25)>q(6,3)$ | [25 态表](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/transitions.txt) | [Laver 表第 6 行](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row6-25x2/proof.zh-CN.md) |
| 在 I3 下，$BB(26)>q(17,5)$ | [26 态表](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/transitions.txt) | [Laver 表第 17 行](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/busy-beaver/row17-26x2/proof.zh-CN.md) |

$BB(208)$ 的下界不依赖大基数公理。这里 $Z_\omega$ 是各有限阶算术的并，$\mathrm{PTO}$ 表示证明论序数。后继层取 $F_{\alpha+1}(n)=F_\alpha^{[n]}(n)$。Lean 验证了空带运行、255 次迭代与 $Z_\omega$ 可证良序的嵌入。序型上界见[纸面证明](bb208/hierarchy.zh-CN.md)。[主定理](bb208/lean/BB208.lean) · [有限核验](bb208/verify.py)

[168 态机](bb168/README.zh-CN.md)采用 [BLTY](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/README.zh-CN.md)。令 $G_0(x)=\mathrm{BLTY}_3(x)-2$，$G_{i+1}(x)=G_i^{[x]}(x)$，$N=\lfloor(\mathrm{BLTY}_5(1)-2)/2\rfloor$。I0 足以证明这个下界。在 PA 上，基础函数 $G_0$ 的全性蕴含 $\mathrm{ZFC}+I1$ 的一致 $\Sigma^0_1$ 反射原理。

[13 至 20 态的逐机比较](bb13-20/README.zh-CN.md)给出八张二色机表、证明和[有限核验](bb13-20/verify.py)。它们从空白带出发的步数逐档超过 [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) 第 13076 版的[对应机表](bb13-20/records/wiki.txt)。14 态的末带保持不变。这八行的小写 $f$ 用 [Wiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) 的 $n$ 次迭代约定。$\omega\uparrow\uparrow k$ 表示 $k$ 个 $\omega$ 的右结合幂塔。详见[换算与时间区间](bb13-20/intervals.zh-CN.md)。[12 态](bb13-20/records/eight12.zh-CN.md)只复核原机。

此前的 [root-20](bb20/README.zh-CN.md) 仍保留其[转移表](bb20/root-20.bbchallenge.txt)、[加强下界](bb20/bounds.zh-CN.md)与[相对 Champions 第 12390 版约 12.82% 的步数增幅](bb20/runtime.zh-CN.md)。仓库原版、Champions 第 12390 版和 root-20 都满足这一界。下界 $F_\alpha(F_\beta(F_\gamma(100)))$ 的三个下标取自第 200 轮的前三棵树。

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad \beta=\omega^{\omega^{\omega+2}+1},\qquad \gamma=\omega^{\omega^2+1}.
$$

## 107、108、112 态二色候选机

[KScan（107 态）](bb107-108-112/kscan107/machine.tm)、[Spool（108 态）](bb107-108-112/spool108/machine.tm) 和 [Sentinel（112 态）](bb107-108-112/sentinel112/machine.tm) 依次改变选行和复制规则。[候选机目录](bb107-108-112/README.zh-CN.md)收录了转移表、Python 检查器和阶段性推导。能否让一台空带机比所有在 ZFC＋I1 中有短停机证明的机器都运行得更久，仍未证明。

## 3 至 10 色的 Laver 表下界

在 I3 假设下，达到 $J_{13}(\gamma_{16})$ 指标以上的空带构造，按 3 至 10 色依次用了 **9、7、5、5、4、4、3、3 态**。若要求已证端点至少为 $q(5)$，依次用了 **11、8、6、5、4、4、4、3 态**。这些是目前收录的最少状态数。4 色的两台 7 态机尚未排出先后。

在 I3 下，5 态 6 色与 4 态 7 色的首次成功阶相同，3 态 10 色更高，4 态 8 色最高。这四台的首次成功阶[都严格介于 $q(16)$ 与 $q(17)$ 之间](multicolor-laver/ordered/q16-q17.zh-CN.md)。

[逐色端点、证明和转移表](multicolor-laver/README.zh-CN.md) · [全部 61 台多色机](multicolor-laver/machines.tsv) · [三倍宽度的判据](multicolor-laver/ordered/triple-criterion.zh-CN.md) · [有限核验](multicolor-laver/verify.py)

## 3 至 10 色图灵机

[构造与复现](multicolor-e0/README.zh-CN.md) · **[25 格新旧下界及来源](multicolor-e0/records.zh-CN.md)** · [转移串与公式](multicolor-e0/records.tsv) · [逐格上界](multicolor-e0/bounds.zh-CN.md)

对照 [Champions 第 13111 版](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13111)，以下 13 格更换转移表，3 格补行，9×3 和 4×5 各改一条转移。比较对象为该版公布的下界。停机和增长证明待独立复核。

| 空白带下界 | 转移表 | 证明 |
| --- | --- | --- |
| $BB(9,3)>f_{\omega^2}(f_4(10^{24}))$ | [Return9x3](multicolor-e0/Return9x3.txt) | [单边改动](multicolor-e0/nine.zh-CN.md) |
| $BB(10,3)>f_{\omega^{\omega^2}}(10^{24})$ | [Deep10x3](multicolor-e0/Deep10x3.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(11,3)>f_{\omega^{\omega^4+2}+\omega^{\omega^3+1}+1}(10^{24})$ | [Column11x3](multicolor-e0/Column11x3.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(12,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^2+1}}}}}}}}(10^{24})$ | [Tri12x3](multicolor-e0/Tri12x3.txt) | [原表，保留旁支](multicolor-e0/forest.zh-CN.md) |
| $BB(13,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega+1}}}}}}}}}}(10^{24})$ | [Tri13x3](multicolor-e0/Tri13x3.txt) | [森林](multicolor-e0/forest.zh-CN.md) |
| $BB(6,4)>f_{\omega^{11}}(10^{24})$ | [Column6x4](multicolor-e0/Column6x4.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | [Carry7x4](multicolor-e0/Carry7x4.txt) | [森林](multicolor-e0/forest.zh-CN.md) |
| $BB(8,4)>f_{\omega\uparrow\uparrow 59}(10^{24})$ | [Carry8x4](multicolor-e0/Carry8x4.txt) | [森林](multicolor-e0/forest.zh-CN.md) |
| $BB(4,5)>f_{\omega+5}^{14}(f_{\omega+4}^{13}(10^{24}))$ | [Delay4x5](multicolor-e0/Delay4x5.txt) | [单边改动](multicolor-e0/four-five.zh-CN.md) |
| $BB(5,5)>f_{\omega^{12}+\omega}(10^{24})$ | [Column5x5](multicolor-e0/Column5x5.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(4,6)>f_{\omega^{18}+\omega^3+1}(10^{24})$ | [Gap4x6](multicolor-e0/Gap4x6.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(3,7)>f_{\omega^2}^{23}(10^{24})$ | [Tail3x7](multicolor-e0/Tail3x7.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(4,7)>f_{\omega\uparrow\uparrow 5}(10^{24})$ | [Forest4x7](multicolor-e0/Forest4x7.txt) | [森林](multicolor-e0/forest.zh-CN.md) |
| $BB(3,8)>f_{\omega^{12}+\omega^6}(10^{24})$ | [Swing3x8](multicolor-e0/Swing3x8.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(4,8)>f_{\omega\uparrow\uparrow 13}(10^{24})$ | [Forest4x8](multicolor-e0/Forest4x8.txt) | [森林](multicolor-e0/forest.zh-CN.md) |
| $BB(3,9)>f_{\omega^{\omega^2}+1}(f_{\omega^{\omega^2}}(10^{24}))$ | [Join3x9](multicolor-e0/Join3x9.txt) | [固定列](multicolor-e0/columns.zh-CN.md) |
| $BB(4,9)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | [Forest4x9](multicolor-e0/Forest4x9.txt) | [森林](multicolor-e0/forest.zh-CN.md) |
| $BB(3,10)>f_{\omega\uparrow\uparrow 23}(10^{24})$ | [Long3x10](multicolor-e0/Long3x10.txt) | [森林](multicolor-e0/forest.zh-CN.md) |

[Tri12 和 Quad7](multicolor/README.zh-CN.md) 是原仓库的两台机器。这里加强了 Tri12 的证明，7×4 换用运行时间更长的 Carry7x4。9×3 与 4×5 沿用 ctpoyo 与 GPT 6.3 Astra 的原表，各改一条转移。9×3 每次 H0 多走两步，4×5 总共多走四步。两项新下界对原表也成立。另见[换起点与启动前缀](multicolor-e0/starts.zh-CN.md)。

### 保持原表的七个下界改进

2×8、2×9 的机器归于 ctpoyo 与 GPT Astra，另五台归于 ctpoyo 与 GPT 6.3 Astra。

| 空白带下界 | 转移表 | 证明 |
| --- | --- | --- |
| $BB(7,3)>f_{\omega+2}(f_{\omega+1}(f_{\omega}(f_5^4(10^{24}))))$ | [Wiki7x3](multicolor-e0/Wiki7x3.txt) | [分层递推](multicolor-e0/seven.zh-CN.md) |
| $BB(8,3)>f_{\omega\cdot 2+1}(f_7(10^{24}))$ | [Wiki8x3](multicolor-e0/Wiki8x3.txt) | [分层递推](multicolor-e0/eight.zh-CN.md) |
| $BB(5,4)>f_{\omega\cdot 2}(f_{\omega+1}(f_8^4(10^{24})))$ | [Wiki5x4](multicolor-e0/Wiki5x4.txt) | [分层递推](multicolor-e0/five-four.zh-CN.md) |
| $BB(3,6)>f_{\omega+1}^{(2\uparrow\uparrow 65537)+1}(2^{(2\uparrow\uparrow 65537)-1}-3)$ | [Wiki3x6](multicolor-e0/Wiki3x6.txt) | [分层递推](multicolor-e0/three-six.zh-CN.md) |
| $BB(2,8)>f_{\omega}(3\cdot(2\uparrow^5 4)/2+2)$ | [Wiki2x8](multicolor-e0/Wiki2x8.txt) | [分层递推](multicolor-e0/two-eight.zh-CN.md) |
| $BB(2,9)>f_{\omega+1}(3\uparrow^4 6)$ | [Wiki2x9](multicolor-e0/Wiki2x9.txt) | [分层递推](multicolor-e0/two-state.zh-CN.md) |
| $BB(2,10)>f_{\omega+1}^{2}(3\uparrow^4 6)$ | [Wiki2x10](multicolor-e0/Wiki2x10.txt) | [分层递推](multicolor-e0/two-state.zh-CN.md) |

## JavaScript 大数高尔夫

[82 字节程序](js-golf/bms-7.golf.js) 的返回值超过 $F_{\lim(\mathrm{BMS})}(7)$，[87 字节程序](js-golf/bms-100.golf.js) 的返回值超过 $F_{\lim(\mathrm{BMS})}(100)$。[全部程序、证明与有界核验](js-golf/README.zh-CN.md)
