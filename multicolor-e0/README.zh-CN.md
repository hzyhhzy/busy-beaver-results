# 3 至 10 色的少状态 Busy Beaver · [English](README.md)

**[25 项完整增长率、Wiki 旧值与来源](records.zh-CN.md)** · [转移串及公式 TSV](records.tsv) · [MediaWiki 草稿](records.mediawiki) · [统一增长证明](growth.zh-CN.md) · [计时上界](bounds.zh-CN.md) · [固定表森林机](forest.zh-CN.md) · [固定列机](columns.zh-CN.md) · [搜索](search/README.md)

三色的 [10 态空带机](Deep10x3.txt) 给出 $BB(10,3)>f_{\omega^{\omega^2}}(10^{24})$。四色的 [6 态空带机](Column6x4.txt) 给出 $BB(6,4)>f_{\omega^{11}}(10^{24})$。若要求固定一张表、在输入中指定任意层数，则三色和四色分别做到 **11 态、6 态**。同一张表还要能从空白带启动时，分别做到 **12 态、7 态**。这些是已实现的状态数，最少性仍待证明。

## 空白带

每行左边选本目录达到至少 $\omega^2$ 下标且工作态较少的空带机，右边选同色中支持任意层数输入的一张空带机。每个数值都是从双向全零带、A 态、头在第 0 格启动的严格下界。颜色数含空白 0，工作态不含 Z，停机步计入总数。小写 $f$ 采用 [Wiki 约定](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy)，函数上标表示迭代次数。

| 色数 | 少状态空带机 | 空带和任意高度输入兼用的机器 |
|---:|---|---|
| 3 | [9 态](Return9x3.txt) · $BB(9,3)>f_{\omega^2}(f_4(10^{24}))$ | [原 12 态](Tri12x3.txt) · $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ |
| 4 | [6 态](Column6x4.txt) · $BB(6,4)>f_{\omega^{11}}(10^{24})$ | [7 态](Carry7x4.txt) · $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$ |
| 5 | [5 态](Column5x5.txt) · $BB(5,5)>f_{\omega^{12}+\omega}(10^{24})$ | [6 态](Forest6x5.txt) · $BB(6,5)>f_{\omega\uparrow\uparrow 27}(10^{24})$ |
| 6 | [4 态](Gap4x6.txt) · $BB(4,6)>f_{\omega^{18}+\omega^3+1}(10^{24})$ | [5 态](Forest5x6.txt) · $BB(5,6)>f_{\omega\uparrow\uparrow 8}(10^{24})$ |
| 7 | [3 态](Tail3x7.txt) · $BB(3,7)>f_{\omega^2}^{23}(10^{24})$ | [4 态](Forest4x7.txt) · $BB(4,7)>f_{\omega\uparrow\uparrow 5}(10^{24})$ |
| 8 | [3 态](Swing3x8.txt) · $BB(3,8)>f_{\omega^{12}+\omega^6}(10^{24})$ | [4 态](Forest4x8.txt) · $BB(4,8)>f_{\omega\uparrow\uparrow 13}(10^{24})$ |
| 9 | [3 态列机](Join3x9.txt) · $BB(3,9)>f_{\omega^{\omega^2}+1}(f_{\omega^{\omega^2}}(10^{24}))$ | [3 态森林机](Forest3x9.txt) · $BB(3,9)>f_{\omega+1}(10^{24})$ |
| 10 | [3 态](Long3x10.txt) · $BB(3,10)>f_{\omega\uparrow\uparrow 23}(10^{24})$ | 同一张表 |

**三色和四色。** 三色另有 [11 态](Column11x3.txt) 的 $BB(11,3)>f_{\omega^{\omega^4+2}+\omega^{\omega^3+1}+1}(10^{24})$ 和 [13 态](Tri13x3.txt) 的 $BB(13,3)>f_{\omega\uparrow\uparrow 10}(10^{24})$。两张三色森林机保留旁支后的更强下界见[逐格表](records.zh-CN.md)。四色 7 态从原 [Quad7](../multicolor/quad/README.zh-CN.md) 的 9 层 $\omega$ 提高到 11 层，再提高到 20 层。另有 [8 态](Carry8x4.txt) 的 $BB(8,4)>f_{\omega\uparrow\uparrow 59}(10^{24})$。

**9 态 3 色的来源。** [Return9x3](Return9x3.txt) 沿用 ctpoyo 与 GPT 6.3 Astra 的 [原表](Wiki9x3.txt)，只把 H0 从 1LA 改成 0RD。分层递推给出 $f_{\omega^2}(f_4(10^{24}))<T(\mathrm{Wiki9x3})<T(\mathrm{Return9x3})$。两台机器都满足新下界，改动使每次 H0 严格多走两步。见[推导](nine.zh-CN.md)。

**三态机。** 7 色用 64 作端标记，从 2210022 启动。第 130 轮的 24 份 22 可保留其中 23 份至宽度充足，得到
$$
 f_{\omega^2}^{23}(10^{24})<T(\mathrm{Tail3x7})<F_{\omega^2}^{24}(10^9).
$$
9 色用三列机从 0033100331 启动，后面的 33 先把参数放大，再交给前面的 331。给出
$$
 f_{\omega^{\omega^2}+1}(f_{\omega^{\omega^2}}(10^{24}))<T(\mathrm{Join3x9})< F_{\omega^{\omega^2}+1}^{2}(10^8).
$$
[列机第 3 节](columns.zh-CN.md)给出下界，[计时上界](bounds.zh-CN.md)还证明它实际跑得比两列表更久。另一张 [3×9 森林机](Forest3x9.txt) 既能从空白带启动，又能从输入读出任意层数。两种启动分别见[森林机第 12 节](forest.zh-CN.md)。

**4 态 6 色。** [Gap4x6](Gap4x6.txt) 把逻辑 0 写为 01、1 写为 1，用复制段里 1 的奇偶性恢复队首。8,457 步后的栏串是 $2^{19},0,1$，时间上界为 $F_{\omega^{19}}(10^8)$。它比 [Column4x6](Column4x6.txt) 实际跑得更久。见[列机第 3.3 节](columns.zh-CN.md)。

## 允许输入时

**固定表，任意高度。** 上表最后一列的 3 至 10 色表均能从一元长度给出 $T>F_{\varepsilon_0}(n)$，这里 $\varepsilon_0[n]=\omega\uparrow\uparrow n$，$F$ 的后继用 $n+1$ 次复合。三色使用两格 O 编码后可降至 [11×3 输入表](Seed11x3.txt)，四色用移动分隔零可降至 [6×4 输入表](Seed6x4.txt)，五色可降至 [5×5 输入表](Seed5x5.txt)，9 色已用 [3×9](Forest3x9.txt) 同时实现两类启动，另保留[较早的输入表](Seed3x9.txt)。从 $n\ge2$ 到实际物理带的公式见[森林机第 5 至 15 节](forest.zh-CN.md)。11×3、6×4 和 5×5 各自的空带表与输入表不同。3×9 的森林表与 3×9 的数值纪录表也是两张。[forest_input.py](forest_input.py) 可以按色数直接给出固定表、头和每一格初带。程序中的固定表只用 $n+3$ 个顶点的单链就能做到
$$
 F_{\varepsilon_0}(n)<T(S_{n+3})<F_{\varepsilon_0}(n+1)\qquad(n\ge2).
$$
同一编码中不加额外燃料，取 $2\le m\le n+2$ 个顶点时，运行时间就低于 $F_{\varepsilon_0}(n)$。单顶点是退化输入，Carry7x4 无限运行，Carry8x4 重启为长链。见[短链下界](growth.zh-CN.md)和[短链上界](bounds.zh-CN.md)。

**按列高增态。** 取 $d\ge2$，输入整数 $t\ge2$，有 $T>F_{\omega\uparrow\uparrow d}(t)$。输入只需要一段同符号串和随表确定的边界。$d$ 编在控制状态中。具体表与输入可由 [family.py](family.py) 生成。按 1 增宽的表只需 $t+2$ 个满栏，少一栏即达不到目标。其余表在 $d,t\le10^{24000}$ 的范围内恰需 $t+2$ 或 $t+3$ 栏，见[最短输入及证明](lengths.zh-CN.md)。

| 色数 | 两列工作态 | 三列工作态 | 一般 $d$ |
|---:|---:|---:|---|
| 3 | [8](Seed8x3.txt) | 10 | 两列 8，其余 [$d+7$](Fast9x3.txt) |
| 4 | [5](Seed5x4.txt) | 7 | $d=3$ 时 7，否则 $d+3$ |
| 5 | [4](Seed4x5.txt) | 5 | $d<5$ 时 $d+2$，此后 [$d+1$](Join6x5.txt) |
| 6 | [3](Seed3x6.txt) | [4](Seed4x6.txt) | $d<5$ 时 $d+1$，此后 [$d$](Join5x6.txt) |
| 7 | [3](Seed3x7.txt) | 4 | $d<4$ 时 $d+1$，此后 [$d$](Join4x7.txt) |
| 8 至 10 | 3 | [3](Join3x8.txt) | $d=2$ 时 3，否则 $d$ |

例如 8 态 3 色输入表、5 态 4 色输入表、4 态 5 色输入表、3 态 6 色输入表都能给出 $F_{\omega^\omega}(t)$。这些输入结果不计作相应 BB 的空带下界。从 8 色起，只要三个工作态就能在三列上跑到 $F_{\omega^{\omega^\omega}}(t)$。这里把清尾和定位最后一个扫描相合在同一态，右侧用一个可移动分隔符分辨两种操作。见[列机第 4 节](columns.zh-CN.md)。

## 与已公布数值的比较

对照 [Champions 第 13111 版](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13111)。13 格有新表超过已列下界，3 格补缺，9×3 和 4×5 各改一条转移，另 7 格只加强原表证明。见[全部原值、署名与完整公式](records.zh-CN.md)。6×5 和 5×6 已有更高的 Veblen 下标下界。本文不以局部试验代替停机证明，以下论证均待独立审阅和形式化。

在 13 格换表项中，除 3×7、8×4 外，原右端均可从不超过 241 的参数出发，复合不超过 20 个下标不超过 $\omega^2+2$ 的函数。原序数各层的最大有限系数至多 11。新下标均至少为 $\omega^3$。因此这十一格的原右端都满足

$$
 \text{原右端}\le f_{\omega^2+2}^{20}(241)<f_{\omega^2+3}(241)
 \le f_{\omega^3}(10^{24}) .
$$

3×7 和 8×4 分别有

$$
\begin{aligned}
 f_{\omega+2}^{5}(f_\omega^{3}(124))
 &\le f_{\omega+2}^{8}(124)<f_{\omega+3}(124)
 \le f_{\omega^2}(124)< f_{\omega^2}^{23}(10^{24}),\\
 f_{\varepsilon_0}(10)&=f_{\omega\uparrow\uparrow 10}(10)
 < f_{\omega\uparrow\uparrow 59}(10^{24}).
\end{aligned}
$$

这里取 $\varepsilon_0[10]=\omega\uparrow\uparrow 10$，若从 $\omega$ 开始编号而取 $\omega\uparrow\uparrow 11$，比较也成立。7×4 还超过了原仓库给出的 $f_{\omega\uparrow\uparrow 9}(10^{24})$。新旧实际运行时间的严格次序见[单独证明](bounds.zh-CN.md)。

这里使用的逐点比较有一个参数条件。若 $\gamma<\beta<\varepsilon_0$ 且 $\gamma$ 的递归最大系数不超过 $s$，则 $F_\gamma(s)\le F_\beta(s)$。对 $\beta$ 归纳即可。后继情形取第一次迭代。极限情形有 $\gamma<\beta[s]$，因为去掉相同的前缀后，末幂为后继指数时新系数是 $s+1$，极限指数时对指数递归即可。固定下标的参数单调性也由[源过程的剪枝](growth.zh-CN.md)给出。对小写 $f$ 在参数减一处使用同一结论，例如 241 对应 $s=240$。以上比较不假设 FGH 对下标无条件单调。

## 复核

用 Python 3.10 或更高版本运行 `python -B check.py` 即可执行全套有限复核，只需标准库。下面各命令也可以单独运行。

~~~text
python -B catalog.py
python -B verify.py
python -B ordinals.py
python -B bounds.py
python -B forest_input.py
python -B forest_input.py 5 12
python -B family.py
python -B lengths.py
python -B four_five.py
python -B three_six.py
python -B five_four.py
python -B seven.py
python -B eight.py
python -B nine.py
python -B two_eight.py
python -B two_state.py
python -B family.py 5 4 10
python -B search/tail.py
python -B search/gate.py
python -B search/carry.py
python -B search/rebuild.py --check
python -B search/rebuild.py --free-boot Deep10x3 --check
~~~

* [seven.py](seven.py) 核对 7×3 的 4,875 组字串实例、模 4 递推和[两种换起点方案](starts.zh-CN.md)。
* [four_five.py](four_five.py) 验证 4×5 的四步延迟和每张表的 2,728 个字串实例。
* [three_six.py](three_six.py) 验证 3×6 的 2,904 组规则及 200 个模运算实例。
* [five_four.py](five_four.py) 检查 Wiki 的 5×4 及 2,084 组规则。[eight.py](eight.py) 核对 Wiki 的 8×3 及 4,159 组规则。[nine.py](nine.py) 逐格比较新旧 9×3，每表 4,069 组测试。
* [verify.py](verify.py) 从每张转移表复核局部动作、实际启动和增宽证书。它还逐格检查每张森林表 4375 个小配置，定长二列表各 400 个，三列表各 1275 个，四列表各 3120 个，五列表各 6475 个。空带森林表逐格跑 60 轮，另对照原 Quad7 的 180 轮。定长空带列机逐格跑 8 轮，再用位串和数字串两套独立递推交叉核对到第 4096 轮。变长 4×6 另有 635 个小配置和 46 个收尾测试，逐格跑 10 轮，交叉核对到第 8192 轮。
* [ordinals.py](ordinals.py) 独立读出树、剪枝、核对正规形与下标。核对 [records.tsv](records.tsv) 中 25 格的转移、参数、迭代次数和状态颜色覆盖。2×10 的符号 9 在巨大前缀以后才出现，该处另用[后期规则](two-state.zh-CN.md)核对。脚本还测试源过程的剪枝和列机的严格下降。
* [bounds.py](bounds.py) 检查上界序数、3×7 的第 131 轮和新旧停机时间比较。[forest_input.py](forest_input.py) 生成固定表的一元输入，无参数时逐格核对每种表的首轮和一、二顶点的短输入。
* [family.py](family.py) 无参数时检查八个色数和多种列高。带参数时依次给出颜色数、列高、输入参数，输出转移与物理初态。`--compact` 统一取 $t+2$ 栏，最多增加一态。[lengths.py](lengths.py) 检查最短输入证明中的常数、前缀及上界序数。
* [search/carry.py](search/carry.py) 搜索 6×4 的移动分隔零、过门和停机。
* [search/gate.py](search/gate.py) 搜索 3×9 的两格门和空带入口。
* [search/tail.py](search/tail.py) 在固定局部编码下自行找出 3×7 的右界、启动和停机边。
* [search/rebuild.py](search/rebuild.py) 从角色、编码、窗口长度和少量启动或收尾选择重新合成转移。可选择放开启动边。搜索成功与否和增长下界的证明是独立的两个问题。
