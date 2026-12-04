# BO 处消去自变量前的 5：固定加法平移

日期：2026-09-28。本文加强 PROOF.zh-CN.md 原来得到的
$H_B(n)<g_B(5n+62)$。约定和基本列桥接完全沿用该证明；
$B=(000)(111)$，BM4[n] 的坏部分总共保留 n+1 份。

**结论。** 对这套 BMS 基本列，
$$
\boxed{H_B(n)<g_B(n+28)\quad(n\ge0),}
\tag{A}
$$
并且
$$
\boxed{H_B(n)<g_B(n+5)\quad(n\ge33).}
\tag{B}
$$
因此自变量前的乘数可以取 **a=1**。这里不声称加法常数 5 或 28 最优。

改进包含两步：按多参数应用的推导规则重新计量嵌入复杂度；
把同时塌缩程序中的线性列表换成平衡二叉树元组。
前一步必须有新的嵌入归纳，后一步必须有保持语义的程序改写；
不能只把原有二元语法高度 5k+41 改写成一个较小数字。

## 1. 应用链高度及嵌入引理

语言、类型阶数、完整变量观测，以及带显式环境的判断
$\Gamma\vdash_m^a t$，均取自
[SEMANTIC-SDH.zh-CN.md](./SEMANTIC-SDH.zh-CN.md)。
令 $\sigma=R+1$、$\Omega=\Omega_\sigma$。

在所有宏完整展开后、没有进行 β 规约的有限项上，定义应用链高度 s：

1. 变量和原始常量的 s 为 0。
2. $s(\lambda x.t)=s(t)$。
3. 把一个应用项唯一写为 $u\,v_1\cdots v_p$，其中 p≥1，u 不是应用项。
   定义
   $$
   s(u\,v_1\cdots v_p)=1+\max\{s(u),s(v_1),\ldots,s(v_p)\}.
   \tag{1}
   $$

这仍按完全展开的项计数。宏内的应用不会消失，
也没有把闭合宏当作原始常量；一串柯里化应用合计一层的理由是，
既有切规则一次就处理函数头及其全部实参。

**引理 1。** 若 M 的所有子项和常量的类型阶数≤d，
则 M 的完整变量观测有界
$$
\Gamma,\vec y\vdash_d^{\Omega c}M\vec y,
\qquad c\le s(M)+d+3.
\tag{2}
$$

**证明。** 对项的有限语法结构归纳。

- 变量：SEMANTIC-SDH 第 7 节的变量引理给出系数≤d+1。
- 原始常量：该文件第 5 节给出统一系数≤d+3。
  特别地，Rec_R 的分支处理器个数增加不增加该系数。
- 抽象：观测 $\lambda x.t$ 时，第一个新观测变量替换 x；
  对 t 的归纳结论应用保持类型的重命名及 β 等式。
  全部变量仍在显式环境中，不删环境，也不增加序数系数。
- 应用：将 M 写为 (1) 的最大应用链。
  由归纳假设，u、各 v_i 的完整观测分别有系数
  $s(u)+d+3$、$s(v_i)+d+3$。
  若还需参数才能得到基本类型，就加入相应的全新变量；
  它们的完整观测有系数≤d+1。
  先用环境扩张把共同的自由变量环境补齐，
  再把所有界提升为 $\Omega c_0$，其中
  $$
  c_0=\max\{s(u),s(v_1),\ldots,s(v_p)\}+d+3.
  $$
  u 的类型阶数≤d，且已有 p≥1 个实参，所以一次切合法。
  所得界为 $\Omega c_0+1\le_1\Omega(c_0+1)$。
  因为 $c_0+1=s(M)+d+3$，得到 (2)。

观测引入的额外变量只属于各自的前提环境；
与原切规则约定一致。因此没有借助隐含的自由变量删减。证毕。

**引理 2。** 对只含最高树类递归器 Rec_R、结构嵌入和构造器的
封闭程序 $M:N\to N$，只要
$$
m\ge\max(1,s(M)+d(M)+6),\qquad x\ge m,
$$
就有
$$
f_M(x)<G_{\mathsf D_0\mathsf D_{R+1}^{m+2}0}(x).
\tag{3}
$$

**证明。** 令 $Q=\lambda z.M(S_0z)$。按 (1)，
$s(Q)\le s(M)+2$；由于 M:N→N，原有 d(M) 已至少为 1。
故引理 1 给出 Q 的嵌入系数≤s(M)+d(M)+5≤m。
补齐系数和切秩，得到
$$
y:N\vdash_m^{\Omega m}Qy.
$$
后续完全使用 SEMANTIC-SDH 第 8、10 节已经证明的步骤：
切消去 m 次，令 $c=\mathsf D_{R+1}^m(\Omega m)$；
代入数词 $\overline{x-1}$；再作保持计算项的第 0 层塌缩，得到
$$
\varnothing\vdash_0^{\mathsf D_0(c(x+1))}M\bar x.
$$
闭合数值抽取和 Schwichtenberg 的 Lemma 3.5 给出
$$
f_M(x)<G_{\mathsf D_0(c(x+1))}(1)
\le G_{\mathsf D_0\mathsf D_{R+1}^{m+2}0}(x),
$$
其中最后一步要求 1≤m≤x，正是这里的条件。
这里只替换了最初的嵌入界，没有改变切消去、塌缩或基本列。证毕。

## 2. 用平衡二叉树保存塌缩分量

固定 k≥1，R=k+1，设
$$
\ell=\lceil\log_2 R\rceil\ge1,\qquad L=2^\ell.
$$
保留 [TREE-PROGRAM.zh-CN.md](./TREE-PROGRAM.zh-CN.md)
中的低类折叠 $F_r^X$、回缩 T_q、嵌入 E、算术、Cons、Head、Tail。
特别地
$$
\mathrm{Head}(\mathrm{Cons}(a,b))=a,\qquad
\mathrm{Tail}(\mathrm{Cons}(a,b))=b,
\tag{4}
$$
且 $T_q(E_{q,R}a)=a$。这些宏仍只使用 Rec_R。

给定 $a_i:O_{i+1}$（0≤i<R），用一个深度恰为 ℓ 的满二叉树保存元组：
第 i 个叶子在 i<R 时放 $E_{i+1,R}a_i$，其他叶子放 $0_R$，
每个内部节点是 Cons(左子树,右子树)。记此编码为 $\langle a_i\rangle_{i<R}^{\rm bal}$。

对 0≤i<R，把 i 写成长度 ℓ 的二进制串 $b_1\cdots b_\ell$，
从最高位到最低位依次选左或右：
$$
w_0=p,\qquad
w_j=\begin{cases}
\mathrm{Head}(w_{j-1}),&b_j=0,\\
\mathrm{Tail}(w_{j-1}),&b_j=1.
\end{cases}
$$
定义封闭投影项 $P_i=\lambda p.T_{i+1}(w_\ell)$。
沿这 ℓ 步反复使用 (4)，最后使用回缩等式，严格得到
$$
P_i\langle a_j\rangle_{j<R}^{\rm bal}=a_i.
\tag{5}
$$
二进制选择串是这个有限项的构造规则，不是额外的运行时原语；
完全展开后就是 ℓ 个显式 Head/Tail 调用。

将 TREE-PROGRAM 第 4、5 节中每个列表元组和投影替换为上述平衡版本，
其余定义逐字保留。具体仍有
$$
Z=\langle\Omega_i\rangle_{i<R}^{\rm bal},
$$
$$
S=\lambda p.\left\langle
L_{i+1,0}\bigl(\lambda n.\mathrm{Mult}_{i+1}(P_i p,S_0n)\bigr)
\right\rangle_{i<R}^{\rm bal},
$$
$$
Q_j=\lambda f.\langle q_{i,j}(f)\rangle_{i<R}^{\rm bal},
\quad
q_{i,j}(f)=\begin{cases}
L_{i+1,j}(\lambda z.P_i(fz)),&j\le i,\\
L_{i+1,0}(\lambda n.P_i(fz_n)),&i<j,
\end{cases}
$$
其中
$$
z_n=\mathrm{It}^{O_j}\,n\,(\lambda z.P_{j-1}(fz))\,\Omega_{j-1}.
$$
令
$$
C_R=\lambda t.F_R^{O_R}\,Z\,S\,Q_0\cdots Q_{R-1}\,t,
\qquad M_k=\lambda n.h(P_0(C_R\Omega_k))n.
\tag{6}
$$
h 仍是原文件的 Hardy 折叠。

原塌缩正确性归纳只使用“编码后再投影取出对应分量”这一接口，
因此可直接用 (5) 逐构造器重做：
零处第 i 个分量为 Ω_i；后继处的分支为 $(\mathsf D_i a)(n+1)$；
j≤i 的分支与塌缩交换；j>i 时迭代
$z_0=\Omega_{j-1}$、$z_{n+1}=\mathsf D_{j-1}(u z_n)$。
各情形均为同一个树塌缩递推。故
$$
P_i(C_R a)=\mathsf D_i a,\qquad
f_{M_k}(x)=\mathcal H_{\mathsf D_0\Omega_k}(x)
=\mathcal H_{JD_k}(x).
\tag{7}
$$

## 3. 全宏展开后的复杂度：对数界

以下均为第 1 节定义的 s，不是旧二元语法高度。

| 宏或项 | s 的上界 |
|---|---:|
| 低类折叠 $F_r^X$、回缩 T_q | 2 |
| 较低类嵌入 $E_{j,s}$，s<R | 3 |
| Ω_j | 4；特别地 Ω_k 为 1 |
| $\mathrm{It}^X$、$\mathrm{Add}_r$、$\mathrm{If}_0^X$ | 3 |
| $\mathrm{Mult}_r$、Cons | 5 |
| Head、Tail | 分别 2、3 |
| P_i | ℓ+4 |
| Z | ℓ+5 |
| S | 2ℓ+8 |
| Q_j | 2ℓ+10 |
| C_R | 2ℓ+11 |
| Hardy 折叠 h | 3 |
| M_k | 2ℓ+14 |

下面给出全称计数依据，而不从有限实例外推。

F_r^X 的 Rec_R 应用是一条完整应用链。
其后继/分支处理器的体至多是一次变量应用，嵌入输入也是一次应用，
所以最大参数高度≤1，整个宏≤2。T_q 同理。
依次代入算术宏的定义，分别增加表中记载的一或两层，
得到嵌入、Ω、It、Add、If、Mult 和 Cons 的界。
Head 的分支参数只调用 f(0)，故≤2；Tail 调用 f(S_0 0)，故≤3。

沿 ℓ 个选择器的路径高度≤ℓ+3；再调用 T_{i+1} 给出
$s(P_i)\le\ell+4$。因此
$s(P_i p)\le\ell+5$。

若各分量的最大 s 为 v，叶子嵌入后至多 v+1，每一层 Cons 增加一层。
由 ℓ 层平衡树归纳，
$$
s(\langle a_i\rangle^{\rm bal})\le\ell+\max(5,v+1).
\tag{8}
$$
零代数取 v≤4，得到 ℓ+5。

后继代数的分量中，Mult 调用的高度≤ℓ+6；外面的 L 再增加 1，
故 v≤ℓ+7。用 (8) 得 $s(S)\le2\ell+8$。

Q_j 的非塌缩分量高度≤ℓ+6。
塌缩分量中，迭代步 $\lambda z.P_{j-1}(fz)$ 的高度≤ℓ+5；
因而 z_n≤ℓ+6，fz_n≤ℓ+7，P_i(fz_n)≤ℓ+8，
最外面的 L 使整个分量≤ℓ+9。
用 (8) 得 $s(Q_j)\le2\ell+10$。

式 (6) 的 C_R 是一条包含所有代数参数的应用链，
所以在最大代数界上只增加 1，得到 2ℓ+11。
在 M_k 中，C_R Ω_k、P_0(C_R Ω_k)、h(P_0(C_R Ω_k))n
再分别增加至多 1，得到
$$
\boxed{s(M_k)\le2\lceil\log_2(k+1)\rceil+14.}
\tag{9}
$$

类型与旧程序相同，平衡树始终放在基本类型 O_R 中。
各递归器返回类型 X 仍是基本类型或 N→N。
实际最大类型阶数≤3；沿用保守上界
$$
d(M_k)\le4.
\tag{10}
$$
宏完全展开后的语法大小可能很大，但引理 1 只使用 (9) 这个高度和 (10) 的类型阶数。

## 4. 对角输入只需固定平移

定义
$$
m_k=2\lceil\log_2(k+1)\rceil+24.
\tag{11}
$$
由 (9)、(10)，m_k≥s(M_k)+d(M_k)+6。
引理 2 与 (7) 给出
$$
\mathcal H_{JD_k}(x)
<G_{\mathsf D_0\mathsf D_{k+2}^{m_k+2}0}(x)
=G_{JT_{k+2,m_k+2}}(x)
\quad(x\ge m_k).
\tag{12}
$$
这里 $T_{r,p}=d_0d_r^p0$，与旧证明相同。

对任意 n≥1，取
$$
y=\max(n+3,m_n).
$$
使用旧证明中已经建立的三个桥接事实：
$$
H_{D_n}^{\rm BM4}(n)+3\le\mathcal H_{JD_n}(n+3),
$$
$$
G_{J\alpha}(x)\le g^{C_1}_\alpha(x+1),
\qquad
g^{C_1}_{T_{r,p}}(t)\le g_B^{\rm BM4}(t+1)
\quad(r\le t,\ p\le t+2).
$$
完整链为
$$
\begin{aligned}
H_B(n)+3
&=H_{D_n}^{\rm BM4}(n)+3\\
&\le\mathcal H_{JD_n}(n+3)\\
&\le\mathcal H_{JD_n}(y)\\
&<G_{JT_{n+2,m_n+2}}(y)\\
&\le g^{C_1}_{T_{n+2,m_n+2}}(y+1)\\
&\le g_B^{\rm BM4}(y+2).
\end{aligned}
\tag{13}
$$
最后一步的参数为 t=y+1、r=n+2、p=m_n+2。
因为 y≥n+3 和 y≥m_n，
$$
r=n+2\le y+1=t,\qquad p=m_n+2\le y+2\le t+2.
$$
所以两个条件都成立，未使用任意序数下标的单调性。

由 (11)—(13) 得到更精确的统一界
$$
H_B(n)<g_B\!\left(
\max\{n+5,\ 2\lceil\log_2(n+1)\rceil+26\}
\right)\qquad(n\ge1).
\tag{14}
$$

**推出对所有输入的 (A)。** 对 k≥1，
$$
2\lceil\log_2(k+1)\rceil\le k+2.
\tag{15}
$$
若 ℓ=1 则直接成立；若 ℓ≥2，则 k≥2^{ℓ−1}，而
$2\ell\le2^{\ell-1}+2$，后者由 ℓ=2 起归纳成立。
因此 (14) 中两个输入都≤n+28。用 g_B 的输入非减性得到 (A) 的 n≥1 情形。
n=0 时，B[0]=D_0=1，所以 H_B(0)=1；既有前缀界给出 g_B(28)≥29>1。

**推出充分大时的 (B)。** 对 n≥33，
$$
2\lceil\log_2(n+1)\rceil+24\le n+3.
\tag{16}
$$
33≤n≤63 时左边为 36；其后令 ℓ≥7，n≥2^{ℓ−1}，
用 $2\ell+21\le2^{\ell-1}$ 即可，该不等式由 ℓ=7 起归纳成立。
故 (13) 可直接取 y=n+3，最终输入为 n+5，得到 (B)。证毕。

## 5. 核对与结论范围

[check-balanced-tree-program.cjs](./check-balanced-tree-program.cjs)
从旧程序生成器的完整定义出发，替换平衡元组及投影，并独立计算应用链高度。
检查了 k=1,2,3,4,5,7,8,12,15,16,20,31,32：
闭合性、每次应用的类型、唯一递归器类 R=k+1、类型阶数及表中各项高度界均通过。
另外 37 个元组投影、18 个有限输入 Hardy 值和 29 个塌缩实例通过；
塌缩实例与独立的递推对照，观察 255 个树节点。
结果保存在 [balanced-tree-program-checkpoints.json](./balanced-tree-program-checkpoints.json)。

这些有限检查只核对编码。全称结论依赖第 1 节的新嵌入归纳、第 2 节的语义归纳、
第 3 节的模板计数，以及旧证明中明确列出的序数分析和基本列桥接。
本次没有新增未经证明的 BMS 或 OCF 比较假设，也不声称整个证明已经由证明助手认证。

所用外部树记号结果仍是 Schwichtenberg 的
[Proofs as Programs](https://www.mathematik.uni-muenchen.de/~schwicht/papers/leeds90/leeds90.pdf)
第 1—3 节；关于 BMS/PSS 的原文依赖见 PROOF.zh-CN.md 第 5 节。
第 4 节原有程序定理没有被当作多树类型定理直接套用。

本次证明的是 **BO 处 a=1 可行**，并未证明相邻层
$g_{BO[k+1]}$ 与 $H_{BO[k]}$ 的精确增长率对应，
也未决定第二个 catching 点的位置。
