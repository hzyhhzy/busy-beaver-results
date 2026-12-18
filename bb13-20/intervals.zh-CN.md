# 把空白带停机时间夹在相邻输入之间

[机表目录](README.zh-CN.md) · [序数运算及两段二进制回放](intervals.py)

首页的小写 $f$ 下界、相邻上界及换算见第 7 节。前六节沿用[本目录的基本列](forest.zh-CN.md)，使用大写 $F$。有限幂塔按 $\omega\uparrow\uparrow 0=1$、$\omega\uparrow\uparrow(k+1)=\omega^{\omega\uparrow\uparrow k}$ 定义。每一行给出一对严格不等式
$$
 F_{\omega\uparrow\uparrow k}(u)<T<F_{\omega\uparrow\uparrow k}(u+1).
$$
这里 $T$ 是表中那一台机器从 A 读全零带的实际步数，包括停机转移。其余同规模机器不受这个上界限制。

| 机表 | $k$ | $u$ | $u+1$ |
|---|---:|---:|---:|
| [Dawn15](worm/dawn15.txt) | 3 | 1 | 2 |
| [Ice16](fir/ice16.txt) | 3 | 3 | 4 |
| [Fir16](fir/fir16.txt) | 3 | 4 | 5 |
| [Boreal16](fir/boreal16.txt) | 3 | 8 | 9 |
| [Column17](records/column17.txt) | 3 | 12 | 13 |
| [公开的 root-20](../bb20/upper.zh-CN.md) | 4 | 1 | 2 |
| [Cap19](cap/cap19.txt) | 4 | 2 | 3 |
| [Column18](records/column18.txt) | 5 | 1 | 2 |
| [Column19](records/column19.txt) | 5 | 6 | 7 |
| [Parity20](parity/parity20.txt) | 8 | 1 | 2 |

逐行时间严格增大。公开表一行引用原作者的上下界。三张 Column 表的两侧估计在[独立的证明](records/columns.zh-CN.md)中。相邻行换层时，$k=3,4,5$ 均有 $F_{\omega\uparrow\uparrow k}(1)\ge F_{\omega+1}(1)>13$，故
$$
 F_{\omega\uparrow\uparrow k}(13)<F_{(\omega\uparrow\uparrow k)+1}(1)\le F_{\omega\uparrow\uparrow (k+1)}(1).
$$
从第 5 层到第 8 层可直接用 $(\omega\uparrow\uparrow 5)+1<\omega\uparrow\uparrow 8$。

## 1. 比较原则

$N$ 是康托正规形的递归最大系数，递归计入指数。$H$ 为基函数取后继的 Hardy 层级。用 [root-20 上界第 1 节](../bb20/upper.zh-CN.md)的逐点比较。若 $\xi\le\zeta,\ N(\xi)\le x$，则 $F_\xi(x)\le F_\zeta(x)$，$H_\xi(x)\le H_\zeta(x)$。有 $H_{\omega^\xi}=F_\xi$，并且函数随正整数输入严格增加。都不需要无条件的下标单调性。

经常要把一个粗上界 $F_r(10^6)$ 放在 $F_{\omega\uparrow\uparrow k}(x)$ 以下。只要
$$
 x\ge 2,\quad \omega\le r,\quad r+1<(\omega\uparrow\uparrow k)[x],\quad N(r+1)\le x,
$$
就能这样做。因为 $F_r(x)\ge F_\omega(2)=F_3(2)>10^6$，故
$$
 F_r(10^6)<F_{r+1}(x)\le F_{(\omega\uparrow\uparrow k)[x]}(x)=F_{\omega\uparrow\uparrow k}(x).
$$

## 2. 最早四张三列表

写 $b_j=\omega^{\omega^j}$，有 $(\omega\uparrow\uparrow 3)[x]=b_{x+1}$。[Dawn15 的两侧估计](worm/dawn_bounds.zh-CN.md)与[其余三张表的上下界](fir/bounds.zh-CN.md)给出 $F_{b_j}(j-1)<T<F_r(10^6)$。

| 机表 | $j$ | $r$ | $N(r+1)$ |
|---|---:|---|---:|
| Dawn15 | 2 | $b_2+1$ | 2 |
| Ice16 | 4 | $b_4\cdot2+2$ | 4 |
| Fir16 | 5 | $b_5+1$ | 5 |
| Boreal16 | 9 | $b_9\cdot2+2$ | 9 |

均有 $r+1<b_{j+1}$。取 $x=j$ 即得。

## 3. 为两张括号机估计总时间

两台机器的停机与森林值下降分别见 [Cap19](cap/README.zh-CN.md) 和 [Parity20](parity/README.zh-CN.md)。取一个已回放的轮首。记当前步数为 $t$，宽度为 $h$，森林值为 $\rho$。树值是以 $\omega$ 为底、孩子树值的自然和为指数的幂，森林值是各根树值的自然和。记 $\rho$ 的最高指数为 $a$，两处所用的 $a$ 都是无限序数。

给一步后的量加撇。每一轮 $\rho'<\rho$，最后的停机轮直接降至空森林。当前顶点数为 $m$，最右深度为 $d$，故数据长度 $2m-2-d\ge m-1$，$m\le h$。非根步骤的续串周期不超过 $2m$，每个周期里两种括号都有。无论在第一个 C 还是第一个 O 截断，均有 $h\le h'\le3h$。删根步宽度不变，计入停机轮时也取 $h'=h$。

轮内访问格数至多 $s=2h'+20$。两台表所有窗口都在从左邻再前一个双格至右端再后三个双格的范围内。Parity20 在外部补 C 时检查的右侧双格也在范围内。区间外固定，已知必停机，故不重复配置。于是 $t'-t\le20s2^s$。

若 $n\ge t+32h+100$，则 $s\le n/4$。取 $n'=F_2(n)=(n+1)2^{n+1}-1$ 后有 $n'>t'+32h'+100$。同时 $N(\omega^2(\rho'+1))\le h'+3\le n$，故
$$
 H_{\omega^2\rho}(n)\ \ge\
 H_{\omega^2(\rho'+1)}(n)
 = H_{\omega^2\rho'}(n').
$$
最后一个等号来自正规形拼接。左乘 $\omega^2$ 把每个幂指数 $e$ 换为 $2+e$，留下足够的末项供拼接。停机时 $H_0(n)=n>T$。两处起点都能取 $n=10^6$，且 $N(\omega^2\rho)\le h+2$。由于 $\omega^2\rho<\omega^{a+1}$，可得
$$
 T<H_{\omega^2\rho}(10^6)\le F_{a+1}(10^6).
$$

## 4. Cap19

[140 轮后](cap/README.zh-CN.md) $t=120048,\ h=135$。首树为 012112234443232，其余树深度至多 3。首树按自然和的完整指数为
$$
 a=\omega^{\omega^{\omega^3+1}+\omega+2}+\omega+1 .
$$
$N(a+2)=3$，且 $a+2<(\omega\uparrow\uparrow 4)[3]=\omega^{\omega^{\omega^4}}$。应用第 1 节取 $r=a+1,\ x=3$，得右界。

左界用从首树剪出的正规子树 01234443232。其指数
$\alpha=\omega^{\omega^{\omega^3+1}+\omega+1}$，而 $(\omega\uparrow\uparrow 4)[2]=\omega^{\omega^{\omega^3}}<\alpha$，$N((\omega\uparrow\uparrow 4)[2])=3$。在 $10^{11}$ 比较即可得
$$
 F_{\omega\uparrow\uparrow 4}(2)<F_\alpha(10^{11})<T.
$$

## 5. Parity20

[100 轮后](parity/README.zh-CN.md) $t=55743,\ h=149$。首树为 0123456787765432，其余树深度至多 5。令 $g(x)=\omega^x$，$v_6=g(\omega+2)$，$v_i=g(v_{i+1}+1)$，$i=5,4,\ldots,1$。首树为正规树，完整指数是 $a=v_1$。有 $N(a+2)=2$ 且 $a+2<(\omega\uparrow\uparrow 8)[2]=g^7(3)$，这里 $g^7$ 表示迭代七次。应用第 1 节取 $r=a+1,\ x=2$，得右界。

对左界，按实参 1 连续展开三次。最内层依次从 $\omega^\omega$ 变成 $\omega^2,\omega\cdot2,\omega+2$，所以
$$
 F_{\omega\uparrow\uparrow 8}(1)=F_{g^6(\omega+2)}(1).
$$
有 $g^6(\omega+2)<a$，较小下标的递归系数为 2。在 $10^7$ 作比较，用首树下界即得
$$
 F_{\omega\uparrow\uparrow 8}(1)<F_a(10^7)<T.
$$

[复核脚本](intervals.py)采用递归元组表示序数，读取两张原始转移表和两段空白带回放，计算整个森林的自然和，再检查上述系数与序数比较。有限检查不替代一般停机证明。

## 6. 13、14 态的时间上界

本节沿用证明中的大写 $F$。记 $T_n$ 为相应主表的实际运行时间。

### 13 态

沿用 [Stack13 第 6 节](records/stack13.zh-CN.md) 的预算 $N=10^4+t$，其中 $t$ 是已经执行的步数。仍写 $U=F_\omega$、$V=F_{\omega+1}$、$R=F_{\omega+2}$。Stack13 第 5 节给出

$$
 F_{\omega+3}(20)=R^{21}(20)<R^{21}(10^{12})<T_{13}.
$$

为证明右界，需对新表本身计时。主体每批与旧表相同。收尾时，余数为 0 就重装，余数为 1 或 2 都只需一个长度可变的循环，吃掉 $a-2$ 对。余数 1 的入口多一个 13 步窗口、一次内层调用和对四个 1 的处理。第 4 节的轨迹中额外栈项至多两个，首轮的特殊尾部也只有四对。每项内部连续移入的一串 $P$ 只需一次扫描，接缝至多触发一次内层。故循环外连同重装至下轮入口，按第 6 节的基本操作计，不超过 64 项。377 步启动到第一次重装并进入首轮也满足这个界。

一项的预算可由 $N$ 放到 $U^{16}(N)$。循环开始时要吃的对都已写在带上，所以次数不超过当时的预算。每批及每次收尾各可用

$$
 U^{16(64+U^{1024}(N))}(N)<V^2(N).
$$

这里 $N\ge10^4$，故 $V(N)=U^{N+1}(N)>16(64+U^{1024}(N))$。首轮入口预算小于 $V^2(10^6)$。每轮从 $d$ 对开始，做 $\lfloor d/3\rfloor$ 批加一次收尾。因 $2d\le N$，有 $2(\lfloor d/3\rfloor+1)\le N+1$，整轮用一次 $R$ 足够。再用 $V(21)>10^6$，得到

$$
 T_{13}<R^{21}\big(V^2(10^6)\big)
 <R^{21}\big(R(21)\big)=F_{\omega+3}(21).
$$

### 14 态

再记 $L=F_{\omega+3}$。由 [Delay14 的九阶段下界](records/nine14.zh-CN.md)，

$$
 F_{\omega+4}(7)=L^8(7)<L^8\big(R^3(10^{12})\big)<T_{14}.
$$

对照机的每个同步块在新机上至多花两倍时间，见[同步证明](records/delay14.zh-CN.md)。下面令 $t$ 为对照机步数，直接用 $N=10^4+2t$，于是最后的 $N$ 也覆盖新机总时间。一次内层调用或扫描仍可用 $U^{16}$ 估计。具体地，[Stack13 第 6 节](records/stack13.zh-CN.md) 的递归树费用上界乘二后，令 $x=U^2(N)$，仍有 $N+200(x+3)^{N+4}<2^{x^2}<U(x)$。固定窗口和至多二次的扫描费用同样有余量。

按九阶段证明第 3、4 节逐层计数。

1. **一批。** 奇数块切分后吃 $m+1$ 对，再处理 01 或最后一个 1。只有吃对的循环长度可变。每次吃一对含一次内层调用和连续移入，按一次基本操作计。准备及收尾连同固定窗口少于 64 项。与 13 态相同，一批的预算不超过 $V^2(N)$。
2. **一次消去六个 0。** 从 $D(j,k,\cdot)$ 开始，先以四零规则和一次内层准备第一批，这段可用 $V^2$。共做 $(k+3)/2$ 批，且入口处已有 $2k$ 个连续的 1。故所需 $V$ 次数至多 $k+5\le N+1$，整次更新可用 $R(N)$。
3. **一个阶段。** 从阶段入口到第一个 $D$ 只用固定次调用。末尾余数 4 直接停机，余数 0 连续移入 $S$ 对并作固定次调用，余数 2 只有一个吃 $S$ 对的循环。转入下一阶段的擦除和 258 步连接也只用常数次扫描与固定窗口。每段循环外的操作都少于 64 项，故入口和收尾各用 $V^2$ 足够，各放宽成一次 $R$。阶段入口已有 $Z$ 个 0，所以总共用至多 $\lfloor Z/6\rfloor+2\le N+1$ 次 $R$，可用 $L(N)$。

关键在第一阶段。322 步后到第一阶段入口只有六次内层调用和固定次扫描，预算小于 $V^2(10^6)<R(10^6)$。第一阶段 $Z=20$，只有三次更新，加上入口和收尾，合计至多五次 $R$。故第二阶段入口预算小于 $R^6(10^6)$。其余八个阶段各用一次 $L$。由于 $R(8)>10^6$，

$$
 T_{14}<L^8\big(R^6(10^6)\big)
 < L^8\big(R^9(8)\big)=L^9(8)=F_{\omega+4}(8).
$$

## 7. 首页的下界与紧度

[Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) 链接的 [Fast-Growing Hierarchy](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) 在后继层用 $n$ 次迭代，并给出 $\varepsilon_0$ 以下的常用基本列。首页直接写有限幂塔，所有下标都严格小于 $\varepsilon_0$，无需选取 $\varepsilon_0[0]$。

| 规则 | 首页 $f$ | 证明 $F$ |
| --- | --- | --- |
| 零层 | $n+1$ | $n+1$ |
| 后继层在 $n$ 处的迭代次数 | $n$ | $n+1$ |
| 末项 $\omega^{\beta+1}$ 替换为 | $\omega^\beta\cdot n$ | $\omega^\beta\cdot(n+1)$ |

极限指数都递归展开。因此对非零极限序数 $\lambda<\varepsilon_0$ 有 $\lambda[n+1]_f=\lambda[n]_F$。由此得到

$$
 \boxed{f_\alpha(n+1)=F_\alpha(n)+1\qquad(0\le\alpha<\varepsilon_0).}
$$

对 $\alpha$ 归纳。零层两边均为 $n+2$。后继层左右都做 $n+1$ 次迭代，逐次用归纳假设可知自变量始终相差一。极限层的下标按上式相同，再用归纳假设即可。这个换算也适用于相同次数的函数迭代。所以对正整数 $x$，有 $f_\alpha(x)=F_\alpha(x-1)+1\le F_\alpha(x)$。以下所有上界只约束相应机表。

### 13 至 17 态

- **Stack13 和 Delay14**　由第 6 节，$f_{\omega+3}(21)<T_{13}<f_{\omega+3}(22)$，$f_{\omega+4}(8)<T_{14}<f_{\omega+4}(9)$。下界中的内层实参分别为 $10^{12}$ 和 $R^3(10^{12})$，有足够余量覆盖换算中的加一。这两行的输入依赖 $f$ 的约定。
- **Dawn15 和 Boreal16**　保留原下标、输入和迭代次数。更强的嵌套下界见 [Dawn15](worm/dawn_bounds.zh-CN.md) 和 [Boreal16](fir/bounds.zh-CN.md)。
- **Column17**　[三列机的下界与上界](records/columns.zh-CN.md)分别给出
  $F_{\omega^{\omega^{13}}}(10^{10})<T_{17}$ 和 $T_{17}<F_{\omega^{\omega^\omega}}(13)=F_{\omega^{\omega^{14}}}(13)$。
  因此无论 $G=f$ 还是 $G=F$，都有

$$
 G_{\omega^{\omega^{13}}}(10^{10})<T_{17}<G_{\omega^{\omega^{14}}}(10^{10}).
$$

这里固定了外部输入，紧的是内层的 13。外部输入仍可增大。例如第 4 节的[宽度下界](records/columns.zh-CN.md)超过 $10^{33}$，满足 $64(10^{20}+2)(16+10)<10^{33}$，所以代入 $10^{20}$ 也足够。

### 18 至 20 态

每行的 $u$ 和 $v$ 分别是使 $F_\alpha(u)<T$ 和 $f_\alpha(v)<T$ 成立的最大整数输入。固定下标后，输入再加一就严格超过该机的总时间。

| 机器 | $\alpha$ | $u$（证明 $F$） | $v$（首页 $f$） |
| --- | --- | ---: | ---: |
| Column18 | $\omega\uparrow\uparrow 5$ | 1 | 2 |
| Column19 | $\omega\uparrow\uparrow 5$ | 6 | 7 |
| Parity20 | $\omega\uparrow\uparrow 8$ | 1 | 2 |

$F$ 的区间见本文开头。换算时还需 $F_\alpha(u)+1<T$。[两张五列机](records/columns.zh-CN.md)把 $F_\alpha(u)$ 的下标展开到所用子树的指数，实参可从 $u$ 增到 $10^{10}$ 仍小于 $T$。对 Parity20，第 5 节展开三次后，实参同样可从 1 增到 $10^7$，再比较到首树的指数。由严格递增性，这三处均有足够余量。因此 $v=u+1$。

**首页要求输入至少为 4。** Column19 取五层塔的输入 6，兼容两套约定。Column18 和 Parity20 分别降至四层和七层。为验证降一层后的大输入，对 $k=4,7$，由第 1 节得

$$
 F_{\omega\uparrow\uparrow k}(1)\ge F_{\omega+1}(1)
 =F_\omega(7)=F_8(7)\ge F_3(7)>10^{10}.
$$

末步只需 $F_2(7)=2047$ 和 $F_2(2047)>10^{10}$。由于 $(\omega\uparrow\uparrow k)+1$ 的递归最大系数为 1，故

$$
 F_{\omega\uparrow\uparrow k}(10^{10})
 < F_{(\omega\uparrow\uparrow k)+1}(1)
 \le F_{\omega\uparrow\uparrow(k+1)}(1).
$$

这证明了 Column18 的四层塔下界。Parity20 的七层塔输入 $10^7$ 还可直接从[九顶点链](parity/README.zh-CN.md)得到。上式表明，完整首树给出的八层塔下界更强。对这两台机器，若输入至少为 4，再高一层就已超过实际时间。更高的有限塔同样如此，因为塔的递归最大系数均为 1，可在相同正整数实参处逐点比较，换到 $f$ 时在实参减一处比较。这里确定的是可用的最大塔高，首页没有把外部输入取到最大。
