# 任意行数的 FGH 到 Hardy 精确变换


这里的辅助矩阵**不要求是标准 BMS 式**，仍按原 BM4 的数值规则展开。
对一个 $h$ 行矩阵 $M$，定义 $W(M)$ 为：先添加一个全零首列，
再把 $M$ 每列的第一坐标加 1，其余坐标不变。因此 $W$ 不增加行数。
在父表中，先添加空列，再按

$$
[]\longmapsto[0],\qquad
[p_0,\ldots,p_r]\longmapsto[p_0+1,\ldots,p_r+1]
\tag{8}
$$

变换原来的各列。新父号全部向前指，数值矩阵的正坐标没有支持空洞。

**一步恒等式。** 设 $Z$ 是全零列，$n\ge0$，右侧的幂表示独立串接：

$$
\begin{aligned}
W(\varnothing)&=Z,\\
W(MZ)[n]&=W(M)^{\frown(n+1)},\\
W(M)[n]&=W(M[n])&&\text{当 }M\text{ 的末列非零}.
\end{aligned}
\tag{9}
$$

第二式的末列只有第一坐标为 1，其坏根是新加的全零首列；原块加
$n$ 个副本，正是 $n+1$ 份 $W(M)$。
第三式中原末列非零，活动行不变，其坏根仍是原坏根，列号整体加 1。
第一坐标整体加 1 不改变原非零坐标的父搜索；高行的父链也保持不变。
旧全零列的新 0-父是外加首列，但它不会插入到旧非零坐标与旧父之间。
坏块的每个数值差及各行是否升高的判定因此不变。
指标 0 只是删末列，也满足第三式。这证明了 (9)，没有调用非标准式的良序性。

定义辅助 Hardy 计算

$$
\mathcal H_{\varnothing}(x)=x,\qquad
\mathcal H_{PZ}(x)=\mathcal H_P(x+1),\qquad
\mathcal H_P(x)=\mathcal H_{P[x]}(x)\quad(P\text{ 末列非零}).
\tag{10}
$$

**定理。** 对每个标准 BMS 式 $M$ 和自然数 $x$，辅助计算终止，且

$$
\boxed{F^{\mathrm{BMS}}_M(x)=\mathcal H_{W(M)}(x).}
\tag{11}
$$

证明对标准 $M$ 作良基归纳。空式由 $W(\varnothing)=Z$ 给出
$x+1$。极限式直接使用 (9) 的第三式和归纳假设。
若 $M=AZ$，则 (9) 的第二式产生 $x+1$ 份 $W(A)$；
每份以全零列开头，活动坏块不会跨越该首列，所以它们依次独立执行。
每份把当前输入 $y$ 变为 $F_A(y)$，最终值恰为
$F_A^{\circ(x+1)}(x)$。归纳同时给出了终止性。

[Atlas 原文](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/laver_table_lower_bounds/proofs/output/iblp-laver-bms-20261013/fixed-index-growth-interface.md)。
