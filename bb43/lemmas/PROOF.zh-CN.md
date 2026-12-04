# BMS 的 BO 处慢增长与 Hardy 的比较

日期：2026-09-28。

**最新加强：自变量前的乘数可取 1。**
在相同 BM4 基本列及零/后继约定下，现已得到
$$
H_{BO}(n)<g_{BO}(n+28)\quad(n\ge0),
\qquad
H_{BO}(n)<g_{BO}(n+5)\quad(n\ge33).
$$
新证明见 [ADDITIVE-SHIFT.zh-CN.md](./ADDITIVE-SHIFT.zh-CN.md)：
将原有程序的列表改为平衡二叉树元组，并按完整应用链证明新的嵌入界，
使所需复杂度降至 $2\lceil\log_2(k+1)\rceil+24$。
本文件以下保留原 (5,62) 证明，作为新证明所用基本列桥接、塔吸收和序数分析的记录。
其中关于“尚未证明 a=1”的表述仅反映这份原证明当时的范围。

---

**结论。** 使用 BM4 基本列和下述零/后继约定，可以取
$$
\boxed{a=5,\qquad b=62.}
$$
具体地，对所有自然数 n，
$$
\boxed{H_{BO}^{\mathrm{BM4}}(n)
      <g_{BO}^{\mathrm{BM4}}(5n+62).}
\tag{1}
$$
结合 $n+g_{BO}(n)\le H_{BO}(n)$，这证明两者在线性改变自变量的意义下具有相同增长率。

这里没有证明 $a=1$ 或 $a=2$ 可行，也没有证明
$g_{BO[k+1]}$ 与 $H_{BO[k]}$ 恰好对应。
下面证明的是用户最初提出的 BO 处线性比较命题。

## 1. 约定

BM4[n] 保留坏部分的原件，再追加 n 个副本，总共 n+1 份。
空矩阵为 0，全零末列为后继。
$$
g_0(x)=0,\qquad g_{\alpha+1}(x)=g_\alpha(x)+1,\qquad
g_\lambda(x)=g_{\lambda[x]}(x),
$$
$$
H_0(x)=x,\qquad H_{\alpha+1}(x)=H_\alpha(x+1),\qquad
H_\lambda(x)=H_{\lambda[x]}(x).
$$
记
$$
B=BO=(000)(111),\qquad
D_k=(00)(11)\cdots(kk).
$$
BM4 直接展开给出
$$
B[n]=D_n,\qquad H_B(n)=H_{D_n}(n).
\tag{2}
$$
D_0=1，D_1=ε_0。后面用到的前缀到达性来自 BM4 本身：
对固定参数 x，M 的下降会经过每个矩阵前缀 P，因此
$$
g_P(x)\le g_M(x).
\tag{3}
$$
由此归纳得 g、H 对输入非减，且 $x+g_M(x)\le H_M(x)$。

## 2. 三个具有统一参数的引理

为避免把“同一序数值”误当作“同一基本列”，中间明确区分三种记号。

- 小写 $d_i$ 为正规 Buchholz 主项算子，$d_00=1$；
  $C_1$ 表示不可数塌缩在第 0 层以 1 为种子的基本列。
- 花体 $\mathsf D_i$ 为树塌缩算子，$\mathsf D_00=\omega$、$\omega[n]=n$；
  其慢增长和 Hardy 函数记为 G、$\mathcal H$。
- J 是从正规 Buchholz 项到树项的正下标基本列翻译。
  特别地
  $$
  JD_k=\mathsf D_0\Omega_k,\qquad
  J(d_0d_r^m0)=\mathsf D_0\mathsf D_r^m0\quad(k,r,m\ge1).
  $$

**引理 A：基本列桥接。** 对 $\alpha<B$、x≥1，
$$
H^{\mathrm{BM4}}_{\tau^{-1}\alpha}(x)+3
  \le\mathcal H_{J\alpha}(x+3),
\tag{4}
$$
$$
G_{J\alpha}(x)\le g^{C_1}_\alpha(x+1).
\tag{5}
$$
此外 $\mathcal H_{J\alpha}$ 对正整数输入非减。

证明见 [BUCHHOLZ-BRIDGE.zh-CN.md](./BUCHHOLZ-BRIDGE.zh-CN.md)、
[TREE-BRIDGE.zh-CN.md](./TREE-BRIDGE.zh-CN.md)。
简要说，PSS 的六类交换引理在 BM4 下标约定下给出
$$
\alpha_{C_1}[n-1]\le\alpha_{\mathrm{BM4}}[n]
 \le\alpha_{C_1}[n+2]\quad(n\ge1).
\tag{6}
$$
这些逐项基本列不等式通过 Bachmann 区间到达性传递到函数；
另把第 0 层种子 1 改为 ω、再转为树基本列，共只需要固定下标平移。
桥接笔记包含 Bachmann 性质和全部平移量的证明。
PSS→Buchholz 的保序双射及六类长交换引理是明确引用的外部依赖，来源见第 5 节。

**引理 B：有限塔吸收。** 令
$$
T_{r,m}=d_0(d_r^m0),\qquad r,m\ge1.
$$
若 t≥1、r≤t、m≤t+2，则
$$
g^{C_1}_{T_{r,m}}(t)\le g_B^{\mathrm{BM4}}(t+1).
\tag{7}
$$

这是 BMS 的具体展开计算，完整推导如下。
$T_{r,m}$ 的矩阵为
$$
R_{r,m}=(00)(11)\cdots(r-1,r-1)
 (r,r)(r+1,r)\cdots(r+m-1,r),
$$
并且
$$
D_{r+1}[j]=R_{r,j+1}.
$$
由 (6) 的函数推论、两个前缀比较，
$$
\begin{aligned}
g^{C_1}_{T_{r,m}}(t)
&\le g^{\mathrm{BM4}}_{R_{r,m}}(t+1)\\
&\le g^{\mathrm{BM4}}_{R_{r,t+2}}(t+1)\\
&=g^{\mathrm{BM4}}_{D_{r+1}}(t+1)\\
&\le g^{\mathrm{BM4}}_{D_{t+1}}(t+1)
=g^{\mathrm{BM4}}_B(t+1).
\end{aligned}
$$
因此这里使用的是实际前缀到达性，不是一般不成立的无条件序数下标单调性。

**引理 C：统一 Hardy 程序界。** 对 k≥1、x≥5k+60，
$$
\mathcal H_{J D_k}(x)
 <
G_{\mathsf D_0\mathsf D_{k+2}^{\,5k+62}0}(x)
=G_{J T_{k+2,\,5k+62}}(x).
\tag{8}
$$

这是证明的主要工作，分为两个已展开的部分。

首先，[TREE-PROGRAM.zh-CN.md](./TREE-PROGRAM.zh-CN.md) 第 2—5 节构造封闭程序 M_k，
使用基本树类型 $O_0,\ldots,O_{k+1}$ 和唯一最高层递归器 $\mathrm{Rec}_{k+1}$。
一次树折叠同时计算全部需要的塌缩算子，然后再作 Hardy 折叠。
对树构造器归纳得到
$$
f_{M_k}(x)=\mathcal H_{\mathsf D_0\Omega_k}(x).
$$
第 6 节逐个宏计算语法高度和类型阶数：
$$
h(M_k)\le5k+41,\qquad d(M_k)\le4.
\tag{9}
$$
这是所有宏展开后的界；分支数增加没有被算成免费操作。

其次，[SEMANTIC-SDH.zh-CN.md](./SEMANTIC-SDH.zh-CN.md) 证明以下数值定理：
只使用最高树类 R 的递归器和结构嵌入的封闭程序 M:N→N，
若 $m\ge\max(1,h(M)+d(M)+6)$，则
$$
f_M(x)<G_{\mathsf D_0\mathsf D_{R+1}^{m+2}0}(x)
\qquad(x\ge m).
\tag{10}
$$
它的关键是带显式类型环境的 Ω 规则。规则保存同一个计算上下文 C[-]；
塌缩时在全称前提中代入原输入项自己，因此从始至终保存原程序，
而不是换成另一个同类型项。
替换引理和切消去给出数值项的界
$$
\mathsf D_0\bigl(c(x+1)\bigr),
\quad c=\mathsf D_{R+1}^{\,m}(\Omega_{R+1}m).
$$
零切、闭合数值判断直接给出数值小于该树界的 G(1)。
Schwichtenberg 的树记号 Lemma 3.5 将它吸收到 (10) 的有限塔中。
该论证在笔记第 3—10 节逐条证明，没有直接套用适用范围不清的 System F 上界。

取 R=k+1、m=5k+60，由
$h+d+6\le5k+51$ 得到 (8)。
因此引理 C 的塔指标、塔高和起效阈值都随 k 线性增长，量词对 k 统一。

## 3. BO 处的合并证明

现在固定任意 n≥1，设
$$
y=5n+60,\qquad r=n+2,\qquad m=5n+62=y+2.
$$
由 (2)、(4)、输入单调性和 (8)，
$$
\begin{aligned}
H_B^{\mathrm{BM4}}(n)+3
&=H_{D_n}^{\mathrm{BM4}}(n)+3\\
&\le\mathcal H_{JD_n}(n+3)\\
&\le\mathcal H_{JD_n}(y)\\
&<G_{J T_{r,m}}(y)\\
&\le g^{C_1}_{T_{r,m}}(y+1)\\
&\le g_B^{\mathrm{BM4}}(y+2).
\end{aligned}
\tag{11}
$$
倒数第二步用 (5)。
最后一步在 (7) 中取 t=y+1；条件逐个满足：
$$
r=n+2\le y+1,\qquad m=y+2\le(y+1)+2.
$$
因此
$$
H_B(n)<g_B(5n+62)\qquad(n\ge1).
$$

n=0 时，$B[0]=D_0=1$，所以 H_B(0)=1。
而 BM4 前缀性质给出 $g_B(t)\ge t+1$（t≥1），故 g_B(62)>1。
(1) 对全部自然数成立。证毕。

## 4. 与相邻层猜想的关系

本证明不建立
$$
g_{D_{k+1}}\asymp H_{D_k}.
$$
如果仅沿上面的塔吸收计算，可以得到一个较弱的统一跨层上界：
$$
H_{D_k}^{\mathrm{BM4}}(x)
 <g_{D_{k+3}}^{\mathrm{BM4}}(x+5)
 \qquad(k\ge1,\ x\ge5k+57).
\tag{12}
$$
理由是在引理 C 中用输入 x+3，随后只吸收到 D_{k+3}，
无需进一步吸收到 BO。塔高 $5k+62\le x+5$ 正好保证所需前缀关系。
这个三层上界和线性阈值已足够推出 (1)，但不能缩成用户猜测的相邻一层。
对 HH 在 ε_0 处由哪一个最小 SGH 层级恰好匹配的问题，本证明也没有给出最优判定。

## 5. 外部依赖与验证范围

本文引用的外部数学结果是：

1. BM4 标准矩阵的良序与展开性质：
   Samuel Vargovčík, [Well-orderedness of the Bashicu Matrix System](https://arxiv.org/html/2307.04606v2)，
   Definition 1.1、Lemma 2.3、Corollary 2.4。
2. PSS→正规 Buchholz 项的保序双射、六类交换关系及对角列翻译：
   p-bot、Naruyoko 的证明及 [pss-proof 源码记录](https://github.com/koteitan/pss-proof)。
   本地 BUCHHOLZ-BRIDGE 第 E 节列出了实际使用的每个文件、声明和下标换算，
   bridge-checkpoints.json 记录已读文件的 blob SHA。
3. 任意有限层树记号的基本列、关系 $<_1$、G 的单调性及有限塔吸收：
   Helmut Schwichtenberg, [Proofs as Programs](https://www.mathematik.uni-muenchen.de/~schwicht/papers/leeds90/leeds90.pdf)，
   第 1—3 节，尤其 Lemmas 3.2—3.5。
   本文自行给出多树类型版本的程序分析；没有把该文只针对自然数递归的第 4 节直接当成多层定理使用。

已有有限检查覆盖 BMS 基本列桥接、正规项 Bachmann 性质和具体程序族的类型、高度及部分语义。
这些检查不代替文中的归纳证明；本文及其外部依赖没有在本地整体经过 Lean 或其他证明助手验证。
因此这里报告的是附有明确文献依赖的数学证明，不是机器认证的定理。
