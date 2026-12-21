# 3 至 10 色的 Laver 表忙碌海狸下界 · [English](README.md)

按颜色数从 3 到 10，达到 $J_{13}(\gamma_{16})$ 指标以上的空带机，**本目录所用的最少工作状态数依次为 9、7、5、5、4、4、3、3**。在相同状态数下比较首次成功的表阶。**4 色的两台 7 态机还不能排出先后**。其余颜色各列一台。这些状态数是已有构造给出的上界，全局最小性仍未证明。

[全部 61 台多色机与紧凑串](machines.tsv) · [运行核验](verify.py) · [有序栈原理](ordered/proof.zh-CN.md) · [有限表换算](ordered/endpoints.zh-CN.md) · [23 态二色搜索范围](binary/README.zh-CN.md)

## 每色最少状态下的端点

在宽度 $2^n$ 的普通 Laver 表中，$\star_n$ 表示表乘法，$q(a,r)$ 是第 $a$ 行的最小正周期首次达到 $2^r$ 的表阶，$q(r)=q(1,r)$。$\min$ 式中的 0 指零剩余类。三倍宽度机按 $3\cdot 2^n$ 试验，区间约束的是这个 $n$。各篇证明中常用表宽代表零。

| 颜色数 | 状态数 | 首次成功的 $n$ 或其已证区间 | 证明 | 空带转移表 |
|---:|---:|---|---|---|
| 3 | 9 | $q(5,3)$ | [普通表](ordered/cursor.zh-CN.md) | [cursor-9x3](ordered/cursor-9x3/machine.txt) |
| 4 | 7 | $q(6,q(6,3))$ | [普通表](ordered/turn.zh-CN.md) | [turn-7x4](ordered/turn-7x4/machine.txt) |
| 4 | 7 | $[q(5,3)+1, q(5)]$ | [三倍宽度](ordered/triple-criterion.zh-CN.md) | [triple-7x4](ordered/triple-7x4/machine.txt) |
| 5 | 5 | $[q(6,3)-1,q(5,3)]$ | [三倍宽度](ordered/solo.zh-CN.md) | [solo-5x5](ordered/solo-5x5/machine.txt) |
| 6 | 5 | $q(5,q(6,3))$ | [普通表](ordered/bridge.zh-CN.md) | [sixfold-5x6](ordered/sixfold-5x6/machine.txt) |
| 7 | 4 | $q(5,q(6,3))$ | [普通表](ordered/bridge.zh-CN.md) | [bridge-4x7](ordered/bridge-4x7/machine.txt) |
| 8 | 4 | $\min\{n: ((5\star_n6)\star_n5)\star_n8\ne0\}$ | [普通表](ordered/cascade.zh-CN.md) | [cascade-4x8](ordered/cascade-4x8/machine.txt) |
| 9 | 3 | $q(6,q(6,3))$ | [普通表](ordered/tail.zh-CN.md) | [tail-3x9](ordered/tail-3x9/machine.txt) |
| 10 | 3 | $\min\{n: (((5\star_n6)\star_n5)\star_n3)\star_n4\ne0\}$ | [普通表](ordered/lower.zh-CN.md) | [lower-3x10](ordered/lower-3x10/machine.txt) |

假设 I3 时所有列出的端点存在，停机步数严格大于相应的 $n$，因此可直接把精确表阶或区间左端写作 $BB(m,k)$ 的严格下界。表里的数都表示试验阶数，实际运行步数另有更高的下界，见各机证明。空带与转移规则本身不依赖大基数假设。$q(13,17)-1$ 正是 $J_{13}(\gamma_{16})$ 的指标，且 $q(6,3)-1>q(13,17)-1$，参见[临界点比较](https://github.com/hzyhhzy/laver-table-results/tree/main/endpoints)和[表阶与指标的换算](https://github.com/hzyhhzy/laver-table-results/tree/main/busy-beaver)。

* **4 色。** [普通表机](ordered/turn.zh-CN.md)首次成功恰在 $q(6,q(6,3))$。[三倍宽度机](ordered/triple.zh-CN.md)已经排除 $q(5,3)$ 本身。若它早于普通表机停机，则 $n-q(5,3)$ 必为奇数，且要同时满足[文末的两个表项等式](ordered/triple-criterion.zh-CN.md#仍可能提前停机的阶)。是否早于、等于或晚于普通表机仍未决定。
* **5 色。** [5 态机](ordered/solo.zh-CN.md)试验宽度 $3\cdot 2^n$。首次成功的 $n$ 仍未确定。即使取区间左端，运行步数也严格超过 $q(6,3)$。
* **6、7、8、10 色。** [一个 4-huge 基数足以推出这四台都停机且运行步数超过 $q(16)$](ordered/four-huge.zh-CN.md)。在 I3 下，首次成功阶[都在开区间 $(q(16),q(17))$ 内](ordered/q16-q17.zh-CN.md)。6 色与 7 色同为 $q(5,q(6,3))$，10 色严格更高，8 色又严格高于 10 色。上界 $q(17)$ 仅针对表阶。
* **二色。** [Goucher 和 GPT Astra 的 24 态机](https://github.com/apgoucher/wa0_beeper/blob/master/q5/README.md)给出 $BB(24)>q(5)$。[本次局部搜索](binary/README.zh-CN.md)没有找到符合要求的 23 态整机。另附[较弱的 24 态变体](binary/row6.zh-CN.md)，不计入多色目录。

## 如果要求表阶至少达到 $q(5)$

每格链接一台满足要求的机器。这里按能够证明的下界统计，4 色的三倍宽度机尚不计入这一档。

| 颜色数 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| 状态数 | [11](ordered/mixed-11x3/machine.txt) | [8](ordered/wide-8x4/machine.txt) | [6](ordered/mixed-6x5/machine.txt) | [5](ordered/sixfold-5x6/machine.txt) | [4](ordered/bridge-4x7/machine.txt) | [4](ordered/cascade-4x8/machine.txt) | [4](ordered/compose-4x9/machine.txt) | [3](ordered/lower-3x10/machine.txt) |

同样是 4 态，[9 色与 10 色的复合迭代](ordered/compose.zh-CN.md)把表阶分别提高到 $q(q(q(5)))$ 和从 5 起迭代 62 次 $q$ 以上。它们比这两种颜色在首表中的构造多用一个状态。

## 构造与文件

* [有序栈](ordered/proof.zh-CN.md)逐步计算左结合乘积。基本版检测 $q(5,3)$，其中[保留旧栈的 7 态 4 色机](ordered/history.zh-CN.md)使用相同的判据。另有[4 态 8 色的周期 32 检测](ordered/repeat.zh-CN.md)、[自乘](ordered/square.zh-CN.md)、[八个 6](ordered/eight.zh-CN.md)、[混合输入](ordered/mixed.zh-CN.md)、[连续自乘](ordered/cascade.zh-CN.md)和[复合迭代](ordered/compose.zh-CN.md)。[三枚 6 后接 4](ordered/tail.zh-CN.md)给出 $q(5,3)<q(6,q(6,3))<q(5)$。
* [另一套递归编码的 5 台机器](multicolor/proof.zh-CN.md)都检测 $q(5)$，沿用早期多色构造。两套编码的所有完整多色机分别有紧凑串、数字转移表和证书。起始带全 0，物理状态 A 对应 1，Z 对应外部停机 0。证书中的角色名可与物理状态名不同。
* [单轮乘法](alternatives/ruler.zh-CN.md)、[5 态 4 色](alternatives/five.zh-CN.md)、[4 态 6 色](alternatives/four.zh-CN.md)、[跳行](alternatives/shortcut.zh-CN.md)、[固定增量](alternatives/additive.zh-CN.md)、[中心判据](alternatives/center.zh-CN.md)和[偏移判据](alternatives/offset.zh-CN.md)属于局部实现或数学判据。它们没有列入空带机的状态数比较。
* [机器清单](machines.tsv)按颜色、状态数排序。星号表示同一阶的普通表乘法，$q$ 的上标表示迭代次数。每行给出端点、证明、文件夹和紧凑串。目录里的三个文件分别是 `machine.txt`、`transitions.txt` 和 `certificate.json`。用 `python -B catalog.py` 可重建清单。

## 复核

在本目录使用 Python 3.10 或以上的标准库，保持断言开启。

~~~sh
python -B verify.py
~~~

这会核对清单、两种转移表示、局部窗口、短栈、初始试验、有限表恒等式、三倍宽度引理和二色的有限搜索。要额外从空带逐步重放有序栈的 56 台程序，可用支持 C++17 的编译器。

~~~sh
c++ -O3 -std=c++17 ordered/direct.cpp -o direct
python -B verify.py --replay ./direct
~~~

C++ 模拟器共执行 6,046,481,823 步，核对 167 个完整配置。5 态 5 色机在宽 6 的准备时刻采用不同状态，由 Python 单独核对，其余两个时刻进入 C++ 重放。保留旧栈的 7 态机把旧数据也纳入整带比较。以上核验覆盖有限实例。关于所有表阶的结论见纸面证明。
