# 两种 Buchholz 基本列的 Bachmann 性质与统一下标桥接

日期：2026-09-27。本文是主任务的辅助证明，**不证明 SGH／Hardy 的最终比较**。A—D 为直接的数学论证；E 引用 PSS 翻译及交换引理，并逐项说明依赖。没有运行 Lean 编译器，不将源码中的声明冒充本地机械验证。

2026-09-28 更新：本文件的桥接已与 TREE-PROGRAM、SEMANTIC-SDH 的新结果合并，
得到最终常数 a=5、b=62，见 PROOF.zh-CN.md。
F、H 节中的“尚缺程序上界”描述的是完成此辅助笔记时的状态。

## A. 记号、两种基本列

用小写 $d_v a$ 表示 Buchholz 主项，以区别于矩阵 $D_k=(00)(11)\cdots(kk)$。有限指标 $v\in\mathbb N$。项是 0 或有限个按非增顺序排列的主项之和；主项按 $(v,a)$ 字典序比较，和按主项列字典序比较。正规性条件为
$$
 d_v a\in OT\quad\Longleftrightarrow\quad
 a\in OT,\quad (\forall t\in G_v(a))\ t<a,
$$
其中
$$
G_v(d_w b)=
\begin{cases}
\varnothing,&w<v,\\
\{b\}\cup G_v(b),&w\ge v,
\end{cases}
$$
且 $G_v$ 对和取并。因此 $u\ge v\Rightarrow G_u(a)\subseteq G_v(a)$。
这些是本节采用的 Buchholz 正规项及顺序，不是对任意形式上的 $\psi$ 表达式的假设。

记 $\Omega_{u+1}=d_{u+1}0$，$1=d_0 0$，$\omega=d_0 1$，并令 $T_u$ 为主项头指标至多为 $u$ 的项，即 $\Omega_{u+1}$ 以下的项。基本列定义域为
$\varnothing,\{0\},\mathbb N,T_u$ 四种。和只在末项展开，
$$
1[0]=0,\qquad \Omega_{u+1}[z]=z.
$$
若 $a=d_v b,\ b\ne0$，则：

1. $\mathrm{dom}(b)=\{0\}$ 时，
   $a[n]=d_v(b[0])\cdot(n+1)$，定义域为 $\mathbb N$。
2. $\mathrm{dom}(b)=\mathbb N$，或为 $T_u$ 且 $u<v$ 时，
   $a[z]=d_v(b[z])$，定义域与 $b$ 相同。
3. $\mathrm{dom}(b)=T_u,\ u\ge v$ 时，令
   $$
   z_{i+1}=d_u(b[z_i]),\qquad a[n]=d_v(b[z_n]).
   $$
   定义域为 $\mathbb N$。

两系统仅在第 3 条的种子不同：
$$
C_1:\ z_0=d_u0;
\qquad
C_\omega:\ z_0=
\begin{cases}\omega,&u=0,\\d_u0,&u>0.\end{cases}
$$
$C_\omega$ 是 Buchholz (2002), Definition 6 所用约定；
$C_1$ 是下面引用的 PSS 形式化中 operB 所用约定。
正规项闭包、基本列严格下降及按参数非减，是使用这两个基本列系统的基础性质。
不可将这里的规则与 Buchholz (1987) 的另一套 hydra 基本列混同。

参考原文：[Buchholz 2002](https://www.mathematik.uni-muenchen.de/~buchholz/articles/f7june.pdf)。
现代规则记录：[Buchholz-rel-ord-6.md](https://github.com/koteitan/pss-proof/blob/main/lean/Buchholz-rel-ord/Buchholz-rel-ord-6.md)。
后者对原稿不可获得的说明已过时；本笔记已直接检查原稿的种子约定。

## B. 三个局部引理

以下对 $C_1,C_\omega$ 均成立。任何非零项的基本列定义域都含 0，因而 $e[0]$ 有意义。

**B1.** 若 $e\ne0$，则
$$
(d_v e)[0]\ \ge\ d_v(e[0]).
\tag{1}
$$
前两种展开规则给出等号；第三种规则使用正种子，且
$e[z_0]\ge e[0]$，故给出不等号。这里后一个单调性也可由 B2 的右端代入描述直接看出。

**B2.** 若 $\mathrm{dom}(b)=T_u$，则有一个右端单孔上下文 $P$，使
$$
b=P[\Omega_{u+1}],\qquad b[z]=P[z]\quad(z\in T_u).
\tag{2}
$$
$P$ 由固定的和式前缀及 $d_j$ 包裹组成，并且沿孔到根路径的每个包裹指标都满足 $j>u$。
这是定义域递归的直接结构归纳：唯有叶子 $d_{u+1}0$ 产生定义域 $T_u$，这个定义域向上穿过 $d_j$ 时必须满足 $j>u$。
该上下文保持严格顺序；对非零 $z\in T_u$，还有 $P[z]\ge z$。

若 $0<d<\Omega_{u+1}$，其定义域只能是 $\{0\},\mathbb N$，或 $T_w$ 且 $w<u$。
因此，沿上述所有包裹，参数 0 的展开都可穿过：
$$
(P[d])[0]=P[d[0]].
\tag{3}
$$
后继体在参数 0 处只产生一份主项，故也满足此等式。

**B3（上下文区间引理）.** 设 $P$ 是由固定和式前缀及主项包裹组成的右端上下文，且 $0<z<w$。若
$$
P[z]<c<P[w],
$$
则以下至少一个成立：
$$
c[0]\ge P[z];
\qquad
c=P[d]\ \text{且}\ z<d<w.
\tag{4}
$$
这里比较涉及的表达式取其相应正规项；证明只用列表字典序和 (1)。

对 $P$ 作结构归纳。孔本身对应第二种情形。
固定和式前缀的情形，由字典序可先删去共同前缀，再应用归纳假设。
若 $P=d_jQ$，写 $c=d_j e+r$，则
$$
Q[z]\le e<Q[w].
$$
若 $r>0$，展开尾项仍保留 $d_j e$，所以 $c[0]\ge d_j e\ge P[z]$。
若 $r=0$，则 $Q[z]<e<Q[w]$。对子上下文 $Q$ 应用归纳假设：
若 $e[0]\ge Q[z]$，由 (1) 得 $c[0]\ge d_j(e[0])\ge P[z]$；
否则 $e=Q[d]$，从而 $c=P[d]$。证毕。

## C. Bachmann 性质的直接证明

**命题 C.** 在不含 $d_\omega$ 的正规项中，若
$\mathrm{dom}(\alpha)=\mathbb N$，则对任意 $n\ge0$，
$$
\alpha[n]<\beta<\alpha
\quad\Longrightarrow\quad
\alpha[n]\le\beta[0].
\tag{5}
$$
$\beta$ 可以具有不可数定义域。这一加强正是归纳中所需的形式。

证明按 $(|\alpha|,|\beta|)$ 的字典序作双重结构归纳。大小计入主项节点和和式节点，**不计头指标的数值**。
不能改成仅按 $\alpha$ 的序数大小归纳：下面的辅助项可能在序数顺序中更大。

若 $\alpha$ 为非单项之和，删去与 $\beta$ 共有的和式前缀，归约到最后主项；第一归纳分量下降。
以下写 $\alpha=d_v b$。

### C1. $b=b_0+1$

此时 $\alpha[n]=p\cdot(n+1)$，其中 $p=d_v b_0$。
由于 $b_0,b_0+1$ 之间没有项，任何介于 $p\cdot(n+1)$ 与 $d_v(b_0+1)$ 之间的正规项，
都以至少 $n+1$ 份 $p$ 起头且还有非空尾部。
展开最后的尾部保留这 $n+1$ 份 $p$，故 (5) 成立。

### C2. $\mathrm{dom}(b)=\mathbb N$

此时 $\alpha[n]=d_v(b[n])$。
若 $\beta$ 在首主项之后有非空尾部，$\beta[0]$ 保留该首项，立得结论。
否则 $\beta=d_v c$，且
$$
b[n]<c<b.
$$
在第一分量更小的项 $b$ 处应用归纳假设，得 $b[n]\le c[0]$；
再由 (1) 得
$$
\beta[0]\ge d_v(c[0])\ge d_v(b[n]).
$$

### C3. $\mathrm{dom}(b)=T_u,\ u\ge v$

用 B2 写 $b=P[\Omega_{u+1}]$，故
$\alpha[n]=d_v P[z_n]$。
有非空尾部的 $\beta$ 仍直接处理；其余写成 $\beta=d_v c$，其中
$$
P[z_n]<c<P[\Omega_{u+1}].
$$
用 B3。若 $c[0]\ge P[z_n]$，再用 (1) 即证。
否则
$$
c=P[d],\qquad z_n<d<\Omega_{u+1}.
\tag{6}
$$
因为 $z_n\ge d_u0$ 且首指标是 $u$，可以写
$d=d_u e+r$。
若 $r>0$，则 $d[0]\ge d_u e\ge z_n$，用 (3)、(1) 即证。
以下设 $r=0$，即 $d=d_u e$。

当 $n=0$ 时：在 $C_1$ 中，以及 $C_\omega$ 的 $u>0$ 情形，
$d>d_u0=z_0$ 意味着 $e>0$，由 (1) 有
$d[0]\ge d_u(e[0])\ge d_u0=z_0$。
剩下 $C_\omega,u=0$：此时 $d>\omega=d_0 1$，故 $e>1$。
逐项检查展开规则得
$$
(d_0 e)[0]\ge\omega\qquad(e>1).
$$
具体说，后继体有 $e[0]\ge1$；自然数定义域的非零极限项满足 $e[0]\ge1$；
不可数定义域的项在正种子处由 (2) 仍为正。故本情形也有 $d[0]\ge z_0$。

当 $n\ge1$ 时，由 $z_n=d_u(b[z_{n-1}])<d_u e$，得
$$
b[z_{n-1}]<e.
$$
正规性在此提供关键的另一边界：
$\beta=d_vP[d_u e]$ 正规，且 $P$ 的所有孔路径指标均 $>u\ge v$，
所以 $e\in G_v(c)$，进而
$$
e<c<b.
$$
设
$$
\alpha'=d_u b,\qquad \beta'=d_u e.
$$
$\alpha'$ 正规，因为 $G_u(b)\subseteq G_v(b)<b$；
$\beta'$ 是正规项 $\beta$ 的子项。
并且 $\mathrm{dom}(\alpha')=\mathbb N$，
$$
\alpha'[n-1]=d_u(b[z_{n-1}])=z_n<\beta'<\alpha'.
$$
虽然 $\alpha'$ 可能比 $\alpha$ 大，
$$
|\alpha'|=|\alpha|,\qquad|\beta'|<|\beta|.
$$
故双重结构归纳合法，给出 $z_n\le\beta'[0]=d[0]$。
最后用 (3)、(1) 得
$$
\beta[0]\ge d_v(c[0])
=d_vP[d[0]]
\ge d_vP[z_n]=\alpha[n].
$$
三种情形穷尽了 $d_v b$ 的自然数定义域。命题证毕。

### 在 BO 端点的补充

添入 $d_\omega0$ 并规定
$$
(d_\omega0)[n]=d_{n+1}0,\qquad
B=d_0(d_\omega0),\qquad B_C[n]=d_0(d_{n+1}0).
$$
正规且可数的 $B$ 以下项不含 $d_\omega$，故已由命题 C 处理。
还需验证端点 $B$ 本身。

令 $B_C[n]<\beta<B$。尾部非空时照旧；单项情形写 $\beta=d_0c$，
$\Omega_{n+1}<c<\Omega_\omega$。
写 $c=d_j e+r$，有 $j\ge n+1$。
若 $r>0$，则 $c[0]\ge d_j e\ge\Omega_{n+1}$；
若 $r=0,e>0$，(1) 给出同一结论。
余下 $c=\Omega_j$ 时，严格不等式迫使 $j\ge n+2$，于是
$$
\beta[0]=d_0\Omega_{j-1}\ge d_0\Omega_{n+1}=B_C[n].
$$
这里 $j-1\ge1$，两个系统的种子相同。因此二者在可数区间 $[0,B]$ 都满足 Bachmann 性质。

上述“不含 $d_\omega$”限制不能删除：对 $\alpha=d_\omega0$，
取 $j>n+1,\beta=d_j0$，就有 $\alpha[n]<\beta<\alpha$ 而 $\beta[0]=0$。
因此必须像这里一样单独处理**可数**端点 $d_0d_\omega0$。

## D. 两种种子的统一比较

**命题 D.** 对可数区间 $[0,B]$ 的每个极限 $\alpha$ 及 $n\ge0$，
$$
\alpha_{C_1}[n]\le\alpha_{C_\omega}[n]\le\alpha_{C_1}[n+1].
\tag{7}
$$

实际证明更强的版本：对所有不含 d_ω、具有自然数定义域的正规项，(7) 均成立，而不先限制其可数性。对记号结构归纳。和、后继体及自然数定义域的包裹，直接应用定义及归纳假设。
不可数定义域 $b$ 的代入由 B2 给出，因此在两系统中相同。
塌缩规则的 $u>0$ 种子也相同；唯一差异是 $u=v=0$。
这时令 $F(z)=d_0(b[z])$，则 $F$ 严格单调，且 $b[1]\ge1$，故
$$
1\le\omega\le F(1).
$$
由迭代单调性，
$$
F^n(1)\le F^n(\omega)\le F^{n+1}(1).
$$
再代入 $d_0b[\,\cdot\,]$，就是 (7)。BO 端点两系统基本列相同。

结合命题 C 和主进度笔记第 10 节的平移传递引理，严格得到
$$
g^{C_1}_\alpha(n)\le g^{C_\omega}_\alpha(n)
\le g^{C_1}_\alpha(n+1),
\tag{8}
$$
$$
H^{C_1}_\alpha(n)\le H^{C_\omega}_\alpha(n),
\qquad
H^{C_\omega}_\alpha(n)+1\le H^{C_1}_\alpha(n+1).
\tag{9}
$$
这里下标平移不依赖于 $\alpha$。这些比较解决了两种种子约定的问题，但尚不是慢／快增长比较。

## E. 从六类 PSS 交换引理得到 BMS 的统一夹逼

本节**引用** PSS 到正规 Buchholz 项的保序双射，以及下列交换引理；
不声称在本文重新证明了该双射和各交换引理的全部长证明。
来源为 p-bot 的终止性证明、Naruyoko 的双射性证明及其现代源码记录：
[pss-proof](https://github.com/koteitan/pss-proof)。
已读源码；未本地编译。以下给出可逐项复核的量词和下标推导。

设 $P_M(m)=\mathrm{Trans}(M_{\rm PSS}[m])$，
$c_M(j)=(\mathrm{Trans}M)_{C_1}[j]$。
PSS 的 $m$ 是坏部分总份数，故
$$
M_{\rm BM4}[n]=M_{\rm PSS}[n+1].
$$
原翻译令单个零列表示 0。BMS 的标准零/后继读法使用
$$
\tau(\varnothing)=0,\qquad
\tau(M)=1+\mathrm{Trans}(M)\quad(M\ne\varnothing),
$$
其中是**左侧序数加法**：无限项不变，有限项增加 1。

对单项、超过两列且具有自然数定义域的 $M$，六类交换引理给出下表。
令 $m=n+1$，且始终要求 $n\ge1$，故 $m\ge2$。

| 情形 | 换成 BM4 下标后的结论 |
|---|---|
| I | $P_M(n+1)=c_M(n)$ |
| II | $P_M(n+1)=c_M(n)$ 或 $c_M(n-1)$ |
| III、IV | $c_M(n-1)<P_M(n+1)<c_M(n+1)$ |
| V，adm | $c_M(n-1)<P_M(n+1)<c_M(n)$ |
| V，非 adm | $c_M(n-1)\le P_M(n+1)<c_M(n+2)$ |
| VI，adm | $P_M(n+1)=c_M(n-1)$ |
| VI，非 adm | $P_M(n+1)=c_M(n)$ |

依赖的具体声明：

- I：condI_exchange1，其三个辅助前提在
  [16b-mono-fseq-rel.lean](https://github.com/koteitan/pss-proof/blob/main/bijectivity/lean/Bijectivity/16b-mono-fseq-rel.lean)
  中由已命名实例供应。
- II：condII_masterCF_exact_of_tailval 的计数只有 0、1 两值；
  [16d-condII-fseq-rel.lean](https://github.com/koteitan/pss-proof/blob/main/bijectivity/lean/Bijectivity/16d-condII-fseq-rel.lean)
  明确给出反解 $m=k+2-\mathrm{cnt}$。
- III、IV：
  [8.4-Trans-fseq-condIII-IV.lean](https://github.com/koteitan/pss-proof/blob/main/lean/8/8.4-Trans-fseq-condIII-IV.lean)
  的 Trans_oper_exchange 给出
  $P_M(m)<c_M(m)$ 和 $c_M(m-1)<P_M(m+1)$；
  所需 producer 在 16b 中供应。
  没有第 1 行父节点的分支具有不可数定义域，因此在这里排除。
- V：
  [8.5-Trans-fseq-condV-close.lean](https://github.com/koteitan/pss-proof/blob/main/lean/8/8.5-Trans-fseq-condV-close.lean)
  的 Trans_oper_exchange_condV_adm_uncond_vc 与
  Trans_oper_exchange_condV_nonadm_uncond_vc。
  非 adm 的下界还使用 16b 中闭式推导的
  $c_M(r)<P_M(r+1)\ (r\ge1)$。
  若 $n\ge2$，取 $r=n-1$ 并利用 PSS 基本列的单调性；
  若 $n=1$，使用 $c_M(0)\le c_M(1)<P_M(2)$。
- VI：
  [8.6-Trans-fseq-condVI-close.lean](https://github.com/koteitan/pss-proof/blob/main/lean/8/8.6-Trans-fseq-condVI-close.lean)
  的 p_8_6_Trans_fseq_condVI_uncond。
  其唯一特殊分支是 $m=1$ 且 adm；由于 $m=n+1\ge2$，本表不涉及该分支。

两列的可数极限单项只有 $\omega,\varepsilon_0$，直接计算：
$$
\omega_{\rm BM}[n]=n+1=\omega_{C_1}[n],
$$
$$
(\varepsilon_0)_{\rm BM}[n]
=d_0^{\,n+1}0
=(\varepsilon_0)_{C_1}[n-1]\quad(n\ge1).
$$
和式的展开只改变最后的单项，故保留共同和式前缀即可。
有限读法的修正只在末单项为 $\omega$ 并产生有限尾部时需要核对，此时两边都是 $n+1$，如上式。
最后，在 BO 端点有
$$
B_{\rm BM}[n]=D_n=B_{C_1}[n-1]\qquad(n\ge1).
$$
因此，由上述引用的交换引理推出对每个极限 $\alpha\le B$ 的**统一**夹逼：
$$
\boxed{\alpha_{C_1}[n-1]\le\alpha_{\rm BM}[n]\le\alpha_{C_1}[n+2]}
\qquad(n\ge1).
\tag{10}
$$
这里已通过 $\tau$ 识别两种记号。不是“对每个项存在某个不同的偏移”。

## F. 由此得到什么，还缺什么

应用 BMS 的 Bachmann 性质、命题 C 和平移传递引理，(10) 推出，对所有 $\alpha\le B,n\ge1$，
$$
g^{C_1}_\alpha(n)\le g^{\rm BM}_\alpha(n+1),
\qquad
g^{\rm BM}_\alpha(n)\le g^{C_1}_\alpha(n+2),
\tag{11}
$$
$$
H^{C_1}_\alpha(n)+1\le H^{\rm BM}_\alpha(n+1),
\qquad
H^{\rm BM}_\alpha(n)+2\le H^{C_1}_\alpha(n+2).
\tag{12}
$$
结合 (8)—(9)，也有
$$
g^{C_\omega}_\alpha(n)\le g^{\rm BM}_\alpha(n+2),
\qquad
H^{\rm BM}_\alpha(n)+2\le H^{C_\omega}_\alpha(n+2).
\tag{13}
$$

因此，如果能在**这里明确规定的** $C_1$ 系统中证明
$$
H^{C_1}_B(t)<g^{C_1}_B(at+b),
$$
则原 BMS 目标严格推出
$$
H^{\rm BM}_B(n)<g^{\rm BM}_B(an+2a+b+1).
\tag{14}
$$
若在 $C_\omega$ 中证明同型不等式，则得到右侧输入 $an+2a+b+2$。

**目前仍未证明或核实该经典系统中的统一慢／Hardy 比较。**
Wainer 的有限迭代归纳定义层级比较的摘要不足以代替这一点。
不能据此宣布原猜想已证，也还不能给出原问题的数值常数 $a,b$。
当前新增的是基本列兼容性的证明及其明确的文献依赖；主目标保持进行中。

## G. 一个已排除的过强前缀猜想

曾考虑把 $C_1$ 基本列的反翻译直接视为某个 BM4 展开的前缀。
若允许下标 0，这一猜想是假的：
$$
M=(00)(11)(22)(22),\qquad
\tau(M)=d_0(\Omega_2+\Omega_2).
$$
$$
\tau(M)_{C_1}[0]=d_0(\Omega_2+\Omega_1)
=\tau((00)(11)(22)(11)).
$$
但 $M_{\rm BM}[0]=(00)(11)(22)$，而每个 $M_{\rm BM}[j]\ (j\ge1)$
都以 $(00)(11)(22)(21)$ 起头；因此该反翻译不是任何 $M_{\rm BM}[j]$ 的前缀。
命题 C 的直接证明不依赖这个前缀猜想。

本轮的有限实验覆盖从 $D_3$ 出发、沿途矩阵列数均不超过 10 的展开闭包，共 37,854 个矩阵；
共 105,240 个正下标比较没有否定 (10) 或正下标版的前缀猜想。
这不是所有标准矩阵的枚举，也不是相应命题的证明。实验不参与上面归纳论证。

## H. 对有限塔下标的吸收引理

下面是 E—F 的一个进一步推论，可把“逐层的程序复杂度界”用于 BO 处的对角线比较。
设 $r,m\ge1$，令
$$
T_{r,m}=d_0(d_r^{\,m}0),
$$
其矩阵翻译为
$$
R_{r,m}=(00)(11)\cdots(r-1,r-1)
(r,r)(r+1,r)\cdots(r+m-1,r).
\tag{15}
$$
这个翻译等式是对角列展开的特殊闭式，可见
[8.6-diagSeq-Trans-fseq.lean](https://github.com/koteitan/pss-proof/blob/main/lean/8/8.6-diagSeq-Trans-fseq.lean)
中的 runSeq_Trans、diagSeq_Trans_fseq。
也可先直接按 BM4 算出
$$
D_{r+1}[j]=R_{r,j+1},
\tag{16}
$$
再用该翻译闭式。其中 $r\ge1$ 很重要；$\varepsilon_0=D_1$ 的有限起点另有一位偏移。

若 $n\ge1,\ r\le n,\ m\le n+2$，则由 (11)、前缀到达性质和 (16)，
$$
\begin{aligned}
g^{C_1}_{T_{r,m}}(n)
&\le g^{\rm BM}_{R_{r,m}}(n+1)\\
&\le g^{\rm BM}_{R_{r,n+2}}(n+1)\\
&=g^{\rm BM}_{D_{r+1}}(n+1)\\
&\le g^{\rm BM}_{D_{n+1}}(n+1)
=g^{\rm BM}_B(n+1).
\end{aligned}
\tag{17}
$$
第二个不等式用前缀 $R_{r,m}$，最后一个用前缀 $D_{r+1}$。
没有用无条件的序数下标单调性。

**一个准确的充分条件。** 若有固定整数 $p,q\ge0$，使每个 $k\ge1$ 都有整数
$r_k,m_k\ge1$，满足
$$
r_k,m_k\le pk+q,
$$
且对所有 $x\ge\max(1,pk+q)$，
$$
H^{C_1}_{D_k}(x)\le
g^{C_1}_{T_{r_k,m_k}}(x),
\tag{18}
$$
那么原 BMS 目标成立，具体可取
$$
a=\max(1,p),\qquad b=\max(2,q)+1.
\tag{19}
$$
证明：令 $y=an+\max(2,q)$，则 $y\ge n+2,pn+q$。对 $n\ge1$，由 (12)、Hardy 输入单调性、(18)、(17)，
$$
H^{\rm BM}_B(n)+2
\le H^{C_1}_{D_n}(n+2)
\le H^{C_1}_{D_n}(y)
\le g^{C_1}_{T_{r_n,m_n}}(y)
\le g^{\rm BM}_B(y+1).
$$
故得到所需严格不等式。有限例外按主笔记第 3 节处理。

这里的 (18) **仍未证明**。本引理的作用是明确剩余的定量要求：塔的指标、塔高和起效阈值均需被层级编号的一次函数统一控制。仅有“对每个 k 存在一些常数”还不够。
