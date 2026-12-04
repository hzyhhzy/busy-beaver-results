# 只使用最高树类递归器的 Hardy 程序族

日期：2026-09-28。本文件给出 SEMANTIC-SDH.zh-CN.md 数值定理所需的具体程序族。
这里使用简单类型和原始树递归，不使用旧笔记中的 System F 接口。

更新：本文件保留原列表编码。采用相同折叠和算术宏的平衡元组版本见
[ADDITIVE-SHIFT.zh-CN.md](./ADDITIVE-SHIFT.zh-CN.md)，其应用链高度为对数级，
已经将 BO 结论加强为固定加法平移。

## 1. 语言、宏展开和目标

固定 k≥1，令 R=k+1≥2，N=O_0。
O_j 表示树类 T_j；构造器为 0_j、S_j、L_{j,i}（i<j）。
唯一原始递归器是 SEMANTIC-SDH 第 1 节的 Rec_R^X。
结构嵌入 E_{j,R}:O_j→O_R 在 j<R 时是原始常量；
E_{R,R} 是 λx.x。

本文件所有宏均为有限的封闭简单类型 λ 项。
计高度前，把宏名替换为它们的完整定义；不把闭合宏算成高度 0，
也不先作 β 规约。允许复制项，但按复制后的语法树高度计数：
变量、原始常量高度 0，应用和抽象分别增加 1。
因此此处的高度界不是共享图大小，也不是运行时间界。

欲构造 M_k:N→N，使
$$
M_k(n)=\mathcal H_{\mathsf D_0\Omega_k}(n)
      =\mathcal H_{J D_k}(n),\qquad
D_k=(00)(11)\cdots(kk).
\tag{1}
$$
花体 $\mathsf D_i$ 为树塌缩算子，矩阵 $D_k$ 是另一种记号。

## 2. 通用辅助项

以下式子中的一串参数均按柯里化解释；没有额外的积类型。

### 2.1 低类折叠也只使用 Rec_R

对 r≤R 和返回类型 X 定义
$$
\begin{aligned}
F_r^X={}&\lambda z:X,\ s:X\to X,\
 \ell_0:(O_0\to X)\to X,\ldots,
 \ell_{r-1}:(O_{r-1}\to X)\to X,\ t:O_r.\\
&\mathrm{Rec}_R^X
 \ z\ (\lambda u,w.sw)\ q_0\cdots q_{R-1}\ (E_{r,R}t),
\end{aligned}
$$
其中
$$
q_j=\lambda f:O_j\to O_R,\ g:O_j\to X.
\begin{cases}
\ell_jg,&j<r,\\
z,&j\ge r.
\end{cases}
\tag{2}
$$
结构嵌入不产生 j≥r 的分支。因此对输入树作结构归纳，F_r^X 恰是 O_r 上的通常折叠。

### 2.2 回缩与较低类嵌入

定义 $T_q:O_R\to O_q$：
用 Rec_R，零代数取 0_q，后继代数取 λu,w.S_qw，
j 分支代数在 j<q 时取 λf,g.L_{q,j}g，在 j≥q 时取 λf,g.0_q。
于是对 t:O_q，
$$
T_q(E_{q,R}t)=t.
\tag{3}
$$
这是逐构造器的结构归纳，且 q=R 时同样成立。
若 j<s<R，定义
$$
E_{j,s}=\lambda t.T_s(E_{j,R}t);
$$
若 s=R 则直接用原始 E_{j,R}。由 (3) 及结构嵌入的可组合性，这就是低类结构嵌入。

树常量和算术由
$$
\Omega_j=L_{j+1,j}(E_{j,j+1}),\qquad
\mathrm{It}^X=\lambda n,f,a.F_0^X\,a\,f\,n,
$$
$$
\mathrm{Add}_r=\lambda a,b.
 F_r^{O_r}\,a\,S_r\,L_{r,0}\cdots L_{r,r-1}\,b,
$$
$$
\mathrm{Mult}_r=\lambda a,n.
 \mathrm{It}^{O_r}\,n\,(\lambda z.\mathrm{Add}_r\,z\,a)\,0_r,
$$
$$
\mathrm{If}_0^X=\lambda n,a,b.F_0^X\,a\,(\lambda w.b)\,n
\tag{4}
$$
给出。它们分别表示规范树 Ω_j、有限迭代、树加法、右乘自然数和零测试。
这里只需对自然数或第二棵树作结构归纳。

## 3. 把各层塌缩结果存入 O_R 列表

不使用高阶 Church 元组，以避免类型阶数随 R 增长。
定义
$$
\mathrm{Cons}=\lambda a:O_R,b:O_R.
 L_{R,0}(\lambda n.\mathrm{If}_0^{O_R}\,n\,a\,b).
\tag{5}
$$
在第 0 个分支取 a，所有正整数分支取 b。

Head、Tail 都用 Rec_R^{O_R}：
零和后继返回 0_R；
j>0 分支返回 0_R；
j=0 分支返回原分支函数 f 的 f(0)、f(1)，忽略递归结果函数。
因此
$$
\mathrm{Head}(\mathrm{Cons}(a,b))=a,\quad
\mathrm{Tail}(\mathrm{Cons}(a,b))=b.
$$

将 $a_i:O_{i+1}\ (0\le i<R)$ 编成右结合列表
$$
\langle a_0,\ldots,a_{R-1}\rangle
 =\mathrm{Cons}(E_{1,R}a_0,
   \mathrm{Cons}(E_{2,R}a_1,\ldots,
     \mathrm{Cons}(E_{R,R}a_{R-1},0_R)\ldots)).
$$
定义封闭投影项
$$
P_i=\lambda p.
 T_{i+1}\bigl(\mathrm{Head}(
     \mathrm{It}^{O_R}\,\bar i\,\mathrm{Tail}\,p)\bigr).
\tag{6}
$$
由有限列表归纳及 (3)，
$$
P_i\langle a_0,\ldots,a_{R-1}\rangle=a_i.
\tag{7}
$$
这里 $\bar i=S_0^i0_0$，其语法高度 i 已计入后面的界。

## 4. 一次折叠同时计算所有塌缩

定义 $C_R:O_R\to O_R$ 为一次 $F_R^{O_R}$ 折叠。
它返回上述列表。三类代数如下。

零代数：
$$
Z=\langle\Omega_0,\ldots,\Omega_{R-1}\rangle.
$$

后继代数：
$$
S=\lambda p.
 \left\langle
 L_{i+1,0}\bigl(\lambda n.
       \mathrm{Mult}_{i+1}(P_i p,S_0n)\bigr)
 \right\rangle_{i<R}.
\tag{8}
$$

j 分支代数的输入是已经折叠各子树的函数 $f:O_j\to O_R$。
令
$$
Q_j=\lambda f.\langle q_{i,j}(f)\rangle_{i<R},
$$
其中
$$
q_{i,j}(f)=
\begin{cases}
 L_{i+1,j}(\lambda z.P_i(fz)),&j\le i,\\
 L_{i+1,0}(\lambda n.P_i(fz_n)),&i<j,
\end{cases}
$$
第二个分支中
$$
z_n=\mathrm{It}^{O_j}
       \,n\,(\lambda z.P_{j-1}(fz))\,\Omega_{j-1}.
\tag{9}
$$
于是
$$
C_R=\lambda t.F_R^{O_R}\,Z\,S\,Q_0\cdots Q_{R-1}\,t.
$$

**塌缩正确性。** 对每个 a∈T_R 和 i<R，
$$
P_i(C_R(a))=\mathsf D_i a.
\tag{10}
$$
对 a 作结构归纳，三个情形分别是：

- a=0：第 i 个分量是 Ω_i，即 $\mathsf D_i0$。
- a=b+1：由归纳假设和 (8)，分支 n 是
  $(\mathsf D_i b)(n+1)$，正是树塌缩的后继规则。
- $a=L_{R,j}(u)$：折叠给出的 f 满足
  $P_i(fz)=\mathsf D_i(u z)$。
  当 j≤i，(9) 的第一种情形与塌缩交换分支。
  当 i<j，(9) 中的迭代准确满足
  $z_0=\Omega_{j-1}$、
  $z_{n+1}=\mathsf D_{j-1}(u z_n)$，
  所以输出分支是 $\mathsf D_i(u z_n)$，正是不可数定义域的塌缩规则。

这里所有递归调用都来自 a 的原子树，不存在对当前整棵 a 的循环调用。

## 5. Hardy 折叠

定义 $h:O_1\to(N\to N)$：
$$
h=\lambda a.
 F_1^{N\to N}
  (\lambda x.x)
  (\lambda f,x.f(S_0x))
  (\lambda u,x.u\,x\,x)
  \ a.
\tag{11}
$$
对可数树作结构归纳，h 满足 Hardy 的零、后继、极限三条递推式。
最后取
$$
M_k=\lambda n.h\bigl(P_0(C_R(\Omega_k))\bigr)n.
\tag{12}
$$
因为 k=R−1，$\Omega_k=L_{R,k}E_{k,R}$ 属于 O_R。
(10)、(11) 证明了 (1)。

## 6. 全宏展开后的统一高度界

记 h 为本文第 1 节的语法高度。逐个模板有：

| 项 | 高度上界 |
|---|---:|
| $F_r^X$ | $R+r+8$ |
| $T_q$ | $R+6$ |
| $E_{j,s}$，s<R | $R+8$ |
| $\Omega_j$ | $R+9$；特别地 $\Omega_k$ 高度 1 |
| $\mathrm{It}^X$ | $R+14$ |
| $\mathrm{Add}_r$ | $R+2r+13$ |
| $\mathrm{Mult}_r$ | $R+2r+20$ |
| $\mathrm{If}_0^X$ | $R+14$ |
| Cons | $R+21$ |
| Head、Tail | $R+6$ |
| $P_i$，i<R | $R+20$ |
| 零代数 Z | $2R+22$ |
| 后继代数 S | $4R+28$ |
| 分支代数 $Q_j$ | $2R+32$ |
| $C_R$ | $5R+31$ |
| h | $R+14$ |
| $M_k$ | $5R+36=5k+41$ |

给出计数细节，避免把表当作数值拟合。
F_r^X 的 Rec 应用体有 R+3 个实参；两个变量抽象的处理器高度≤3，
所以体高度≤R+5，再加 r+3 个参数抽象得到 R+r+8。
T_q 的 Rec 体同样≤R+5，加一个抽象即可。
其余算术项按 (4) 的应用数与抽象数直接计数。

若 R 个列表分量的最大高度为 v，由 (5) 的两个实参应用和最多 R 层列表嵌套，
$$
h(\langle a_i\rangle_{i<R})\le
 \max(2R+22,\ v+R+3).
\tag{13}
$$
在 (8) 中单个分量的高度≤3R+24，故加上列表和 λp 后≤4R+28。
在 (9) 中，非塌缩分量≤R+23；
塌缩分量的迭代步 λz.P_{j-1}(fz) 高度≤R+22，
因而 z_n 高度≤R+24，整个分量≤R+28。
用 (13) 再加 λf，得到 Q_j 的界 2R+32。

C_R 的应用体中，F_R、Z、S、各 Q_j 对最终高度的贡献分别不超过
$$
3R+11,\quad3R+25,\quad5R+30,\quad3R+33.
$$
R≥2 时最大值≤5R+30，加外层抽象得到 5R+31。
(11) 的四个应用和一个抽象给出 R+14。
(12) 在 C_R 的界之上最多增加 5，得到最终的 5R+36。

全部实际实例的返回类型 X 为基本类型或 N→N。
这些类型的阶数至多 1；Rec_R^X 的阶数至多 3，
所有辅助项及其子项的类型也至多 3。因此保守地记
$$
h(M_k)\le5k+41,\qquad d(M_k)\le4.
\tag{14}
$$
分支数 R 增加的是柯里化参数个数，不增加箭头类型的阶数。
列表表示也没有引入随 R 增长的类型阶数。

## 7. 代入序数分析

SEMANTIC-SDH 第 10 节证明：h、d 是上述程序界时，
m≥max(1,h+d+6)、x≥m 蕴涵
$$
f_M(x)<G_{\mathsf D_0\mathsf D_{R+1}^{m+2}0}(x).
$$
取 $m_k=5k+60$。由 (14)，$h+d+6\le5k+51<m_k$，所以
$$
\boxed{
\mathcal H_{J D_k}(x)
 <G_{\mathsf D_0\mathsf D_{k+2}^{\,5k+62}0}(x)
 \quad(k\ge1,\ x\ge5k+60).
}
\tag{15}
$$
塔的头指标、塔高和起效阈值因此全都受 k 的同一个一次函数控制。

## 8. 有限实现检查的准确作用

check-tree-program.cjs 按上述模板构造完全有类型的语法树，检查闭合性、
应用类型匹配、最大类型阶数、全部递归器的指标，以及宏展开语法高度。
k=1,2,3,4,5,8,12,20 的实际高度为 5k+40，最大类型阶数为 3，
全部 Rec 指标都为 k+1，符合 (14)。

另外检查了 18 个有限输入的 Hardy 值和 29 个含不可数分支的塌缩实例；
后者以独立的树塌缩递推作对照，共观察 255 个树节点。
结果保存在 tree-program-checkpoints.json。
这些检查可发现编码错误；全称正确性和全称高度界分别来自第 4—6 节的归纳与模板计数。
它们不是对 SEMANTIC-SDH 序数分析的机器验证。
