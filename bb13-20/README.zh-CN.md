# 二色忙碌海狸的 13 至 20 态下界 · [English](README.md)

从全零双向带出发，以下八台机器都停机。逐档比较实际总步数，**13 至 20 态各有一台机器严格超过 [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) 第 13076 版的同一状态数下的机表**。12 态只复核了[原机的八轮计算](records/eight12.zh-CN.md)。14 态延长了运行时间，末带和读头位置与原机相同。

[九张对照机表](records/wiki.txt)取自 2026 年 12 月 18 日的二色栏。这里比较的是这九张具体机表。结果是纸面证明和有限复核，尚未经过独立审阅或证明助理形式化。

## 八张主表

从 A 读第 0 格，读 0、读 1 的动作依次排列。Z 是独立停机态，时间 $T$ 计入最后一次写入。机名链接为 BBChallenge 单行表，数字表用 0 起算、H 停机。每一行给出 $BB(n)\ge T>B$。

| 态数 | 机表 | 步数下界 $B$ | 证明 |
| ---: | --- | --- | --- |
| 13 | [Stack13](records/stack13.txt) · [tm](records/stack13.tm) | $f_{\omega+3}(21)$ | [19 轮增至 21 轮](records/stack13.zh-CN.md) |
| 14 | [Delay14](records/delay14.txt) · [tm](records/delay14.tm) | $f_{\omega+4}(8)$ | [每次匹配多走两步](records/nine14.zh-CN.md) |
| 15 | [Dawn15](worm/dawn15.txt) · [tm](worm/dawn15.tm) | $f_{\omega^{\omega^2}}(10^{12})$ | [三列虫游戏](worm/dawn_bounds.zh-CN.md) |
| 16 | [Boreal16](fir/boreal16.txt) · [tm](fir/boreal16.tm) | $f_{\omega^{\omega^9}\cdot 2}^{2}(10^{16})$ | [三列机的长初始串](fir/bounds.zh-CN.md) |
| 17 | [Column17](records/column17.txt) · [tm](records/column17.tm) | $f_{\omega^{\omega^{13}}}(10^{10})$ | [三列机](records/columns.zh-CN.md) |
| 18 | [Column18](records/column18.txt) · [tm](records/column18.tm) | $f_{\omega\uparrow\uparrow 4}(10^{10})$ | [五列机](records/columns.zh-CN.md) |
| 19 | [Column19](records/column19.txt) · [tm](records/column19.tm) | $f_{\omega\uparrow\uparrow 5}(6)$ | [五列机](records/columns.zh-CN.md) |
| 20 | [Parity20](parity/parity20.txt) · [tm](parity/parity20.tm) | $f_{\omega\uparrow\uparrow 7}(10^7)$ | [奇偶扫描森林机](intervals.zh-CN.md) |

表中 $f$ 采用 [BusyBeaverWiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) 的 $n$ 次迭代和 $\omega[n]=n$。符号 $\omega\uparrow\uparrow k$ 表示 $k$ 个 $\omega$ 组成的右结合幂塔。八行都不依赖 $\varepsilon_0$ 基本列的起点。证明中的 $F$ 用 $n+1$ 次迭代和 $\omega[n]=n+1$。两套写法的[换算与时间区间](intervals.zh-CN.md)见第 7 节。

## 怎样超过对照机

- **13 态**　[Stack13](records/stack13.zh-CN.md) 改写 M13_19 的两条转移并改变初态。旧机总时间小于 $F_{\omega+2}^{20}(10^6)$，新机停机时仅 1 的个数就超过 $F_{\omega+2}^{21}(10^{12})$。证明分别从两表推导，并核对了旧机公布的 19 个余数。
- **14 态**　[Delay14 的同步证明](records/delay14.zh-CN.md)把原机中的每个 E0、F1 连续块由两步变为四步。若共 $K$ 次，则新机恰好多走 $2K$ 步。[九阶段分析](records/nine14.zh-CN.md)表明，仅增量就大于表中下界。两机的末带 1 数相等。
- **15 态**　实际时间依次严格增大的是 W2、[Delay15](clock/README.zh-CN.md)、[Ladder15](ladder/README.zh-CN.md) 和 [Dawn15](worm/dawn.zh-CN.md)。最后一步用 Ladder15 的上界和 [Dawn15 的下界](worm/dawn_bounds.zh-CN.md)。
- **16 至 19 态**　[对照机的时间上界](records/reference.zh-CN.md)均小于 Dawn15 的下界。[Boreal16](fir/README.zh-CN.md) 和[三张 Column 表](records/columns.zh-CN.md)再按[时间区间](intervals.zh-CN.md)逐台严格提高。16、17 态对照机的证明引用 maxilism 的 G45 模 9 结果，复核脚本不重跑该 Coq 工程。
- **20 态**　对照表与本仓库的 [root-20](../bb20/README.zh-CN.md) 完全一致。[Parity20](parity/README.zh-CN.md) 在第 100 轮已有深度为 8 的树。由[时间区间](intervals.zh-CN.md)，它和 Column18、Column19、Cap19 都超过 [root-20 的总时间上界](../bb20/upper.zh-CN.md)。

## 固定数值和任意深度输入

17 至 20 态的四条下界把 $f$ 换成 $F$ 也成立。17 态固定输入时，指数 13 再加一就超过机器总步数。18、20 态要求输入至少为 4 时，表中塔高已最大，输入本身仍有余量。19 态固定五层塔时，最大整数输入按 $f$ 为 7，按 $F$ 为 6，表中取两者都成立的 6。详见[时间区间](intervals.zh-CN.md)和[三列的统一上界](fir/lanes.zh-CN.md)。

下文沿用[证明中的大写 $F$](forest.zh-CN.md)。另一项问题是固定同一张机表，让线性长度的输入族对每个 $n\ge4$ 都满足 $T(n)>F_{\varepsilon_0}(n)$。本目录有三种构造。

| 机表 | 预置输入 | 全零带表现 |
| --- | --- | --- |
| [15 态解释器](unary/short.zh-CN.md) | 总长 $4834+4n$，中间重复 0111 | 从 A 出发不停机 |
| [Cap18](cap/sparse.zh-CN.md) | 仅第 $0,2n+128,2n+130$ 格写 1 | 所有工作态起步都在 62 步内停机 |
| [Cap19](cap/family.zh-CN.md) | $(10)^{n+64}$，F 读倒数第二个 0 | [另有空白带大数证明](cap/README.zh-CN.md)，实际时间低于 Column19 |

另有 [Counter12](records/counter12.zh-CN.md) 在指定输入上超过 $F_{\omega+3}(n)$。这些输入族都单列，不计入上面的空白带比较。

## 复核

在仓库根目录运行[统一复核脚本](verify.py)，使用 Python 3.9 或更高版本的标准库，保留断言。

~~~text
python bb13-20/verify.py --tables
python bb13-20/verify.py
~~~

第一条检查快照摘要、两种表格式、20 态对照表和空带状态访问情况。八台主机在前 95 步内都用齐了工作态。第二条再运行各篇的有限复核，包括启动段、局部窗口、余数轨道和数值不等式。一般停机性和快增长下界由各篇的归纳论证给出。单篇命令以本目录为起点，只有复现可选的候选搜索或逐格长回放时才需要 C++ 编译器。
