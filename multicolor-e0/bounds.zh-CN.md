# 各台机器的停机时间上界

[总表](README.zh-CN.md) · [下界与定义](growth.zh-CN.md) · [上界有限核验](bounds.py)

上界只约束列出的具体表。下列比较能直接得到**实际停机时间**的严格次序。

$$
\begin{aligned}
 T(\text{Wiki9x3})&<T(\text{Return9x3}),\\
 T(\text{Delay4x5})&=T(\text{Wiki4x5})+4,\\
 T(\text{Tri12})&<T(\text{Tri13}),\\
 T(\text{Quad7})&<T(\text{Forest7x4})<T(\text{Carry7x4}),\\
 T(\text{Forest3x10})&<T(\text{Long3x10}),\\
 T(\text{Forest8x4})&<T(\text{Carry7x4})<T(\text{Long8x4})<T(\text{Carry8x4}),\\
 T(\text{Column10x3})&<T(\text{Deep10x3}),\\
 T(\text{Column3x8})&<T(\text{Swing3x8}),\\
 T(\text{Column4x6})&<T(\text{Gap4x6}),\\
 T(\text{Forest3x9})&<T(\text{Column3x9})<T(\text{Join3x9}).
\end{aligned}
$$

特别是四色的变化可以和原仓库的 [Quad7](../multicolor/quad/README.zh-CN.md) 直接比较。9×3 由[逐次比较 H0 的步数](nine.zh-CN.md)得出。4×5 有[相同配置的四步延迟](four-five.zh-CN.md)。对 Wiki 的其他机器没有采用相同的上界分析。

## 1　按下降序数计时

用 $\mathcal H_\alpha(s)$ 表示把序数 $\alpha$ 的正规森林代入[源过程](growth.zh-CN.md)所得的末参数。由正规树求值及从右到左的复合顺序有

$$
\begin{aligned}
 \mathcal H_0(s)&=s,\\
 \mathcal H_{\omega^\lambda}(s)&=F_\lambda(s),\\
 \mathcal H_{\alpha+1}(s)&=\mathcal H_{\alpha}(s+1),\\
 \mathcal H_{\alpha}(s)&=\mathcal H_{\alpha[s]}(s) \quad(\alpha\text{ 为极限}).
\end{aligned}
$$

这里用 $s+1$ 份的基本列。最后一式也可直接从最右树展开看出。参数单调来自源过程的剪枝引理。记 $\|\gamma\|$ 为包括指数内部在内的最大有限系数。若 $\gamma<\alpha$ 且 $\|\gamma\|\le s$，则 $\mathcal H_\gamma(s)\le\mathcal H_\alpha(s)$。对 $\alpha$ 归纳，后继用参数单调，极限用 $\gamma<\alpha[s]$。后一个不等式的证明见[总表](README.zh-CN.md)中的逐点比较。

在每轮的逻辑入口，用 $\alpha$ 表示森林的自然和值，或列串的 $V$ 值。两者都严格下降。令 $t$ 为至今已用的真实转移数，$h$ 是当前宽度。取

$$
 s=t+10^4(h+10)^2,\qquad A(\alpha)=\omega^2\cdot\alpha .
$$

乘号是普通序数乘法，$\omega^2$ 在左侧。下一轮的参数记为 $t',h',s'$，下降后的序数记为 $\beta$。以下只用三个粗界。

$$
 h'\le4h+1,\qquad t'-t\le 10^3(h+10)^2,\qquad
 \|\beta\|\le h'.
$$

* 森林至多有 $h$ 个顶点。非根时，预置 C 的表至多在旧宽度以外再走一个周期才找到 C，周期最多 $3h$ 个物理格。隐式游标表至多再等一个周期找到 O，3×10 最多多用两格。根步宽度不增。找父亲时最多处理 $h$ 个普通括号，每个至多触发一趟往返。复制时每次新增一个括号或从队列中去掉一个括号，填充至多 $4h+1$ 个括号，清队列再用至多 $4h+1$ 次。每趟左右各至多 $4h+4$ 格，跨一个括号的局部动作最多三步，另计两端转向和读源。按每趟 $40(h+10)$ 步计，再加清尾与停机，也在上述界内。
* 除下述变长编码外，对[列机表](columns.zh-CN.md)的空带实例用此估计，$d\le3$。$|X|\le h+3$，$\#_1(X)\le h$，$\Delta\le2$。补到旧宽度用至多 $h$ 次，额外保留零和清空队列至多再用 $|X|+2\#_1(X)$ 次。每趟左右各越过至多 $h+3$ 个队列符号，端部窗口各至多九步。最初定位、收尾和最后一次过门再按 $10(h+10)$ 步计即可。提前写下一轮的表按实际到达 $G_1$ 处划分，首次有尾零时也只多走一遍尾段。
* 自然和按同幂加系数。对新森林，每个系数不超过其顶点数。列串按正段递归，每个系数不超过栏数。两者均不超过新宽度。空串取 0。

因此 $s'<20s\le F_2(s)$。若还要另走少量末尾转移，空串时的 $10^4(h+10)^2$ 已覆盖这一段。$\omega^2$ 左乘只将有限指数加二，对无穷指数没有影响，故
$$
 \|A(\beta+1)\|\le h'+3\le s,\qquad A(\beta+1)\le A(\alpha).
$$
最后添上的一项 $\omega^2$ 与左侧各项已经排好次序，故

$$
 \mathcal H_{A(\alpha)}(s)
 \ \ge\ \mathcal H_{A(\beta+1)}(s)
 \ =\ \mathcal H_{A(\beta)}(F_2(s))
 \ \ge\ \mathcal H_{A(\beta)}(s').
$$

一直用到空串。任何已证入口都给出 $T<\mathcal H_{A(\alpha)}(s)$。这一步同时计入了启动和停机，避免只估逻辑轮数。

## 2　空带上界

对以下各表，从首次采用的启动配置算得 $s<10^8$，且 $A(\alpha)=\omega^\lambda$。下表直接列出各台机器运行时间的严格上界。可用 [bounds.py](bounds.py) 从[森林机](forest.zh-CN.md)和[列机](columns.zh-CN.md)的初串独立复算。

| 表 | 停机步数上界 | 表 | 停机步数上界 |
|---|---|---|---|
| Column10x3 | $F_{\omega^{12}}(10^8)$ | Deep10x3 | $F_{\omega^{\omega^2+1}+1}(10^8)$ |
| Column11x3 | $F_{\omega^{\omega^5}}(10^8)$ | Column6x4 | $F_{\omega^{11}+1}(10^8)$ |
| Tri12 原表 | $F_{\omega\uparrow\uparrow 9}(10^8)$ | Tri13 | $F_{\omega\uparrow\uparrow 11}(10^8)$ |
| Quad7 原表 | $F_{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 6)+1}}}}}(10^8)$ | Forest7x4 | $F_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 6)+1}}}}}}}(10^8)$ |
| Carry7x4 | $F_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 11)+\omega}}}}}}}}}}}(10^8)$ | Carry8x4 | $F_{\omega\uparrow\uparrow 60}(10^8)$ |
| Column5x5 | $F_{\omega^{13}}(10^8)$ | Forest6x5 | $F_{\omega\uparrow\uparrow 28}(10^8)$ |
| Column4x6 | $F_{\omega^{11}}(10^8)$ | Forest5x6 | $F_{\omega\uparrow\uparrow 9}(10^8)$ |
| Forest4x7 | $F_{(\omega\uparrow\uparrow 6)+1}(10^8)$ | Forest4x8 | $F_{\omega\uparrow\uparrow 14}(10^8)$ |
| Column3x8 | $F_{\omega^3+\omega^2+2}(10^8)$ | Swing3x8 | $F_{\omega^{12}+\omega^7+1}(10^8)$ |
| Column3x9 | $F_{\omega^{22}+1}(10^8)$ | Forest4x9 | $F_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 10)+1}}}}}}}}}}}}(10^8)$ |
| Forest3x10 | $F_{\omega\uparrow\uparrow 4}(10^8)$ | Forest8x4 | $F_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 8)+1}}}}}}}}}(10^8)$ |
| Long3x10 | $F_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 10)+1}}}}}}}}}}+1}}}}}(10^8)$ | | |

[Long8x4](Long8x4.txt) 启动时另有一个孤根。用深度至多 37 即可给出 $A(\alpha)<\omega\uparrow\uparrow 38$，因为每棵高度至多 $j$ 的树的任意有限自然和小于 $\omega\uparrow\uparrow (j+1)$，左乘 $\omega^2$ 只改变有限指数。此处 $\|A(\alpha)\|\le 57$。故 $T(\text{Long8x4})<F_{\omega\uparrow\uparrow 37}(10^8)$。原先较短启动的 Forest8x4 的上界下标 $\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 8)+1}}}}}}}}<\omega\uparrow\uparrow 35$，严格小于 Long8x4 下界所用的下标。再由 $\omega\uparrow\uparrow 37<\omega\uparrow\uparrow 59$ 与参数的余量，Long8x4 的实际步数小于 Carry8x4。

三色的两张空带森林表从 11、13 个顶点的单链启动。两格 O 使第 1 节的周期成本至多为 $3h$，最后一次过门使用 6 或 54 步，仍在原估计以内。于是 $T(\mathrm{Tri12})<F_{\omega\uparrow\uparrow 9}(10^8)<f_{\omega\uparrow\uparrow 10}(10^{24})<T(\mathrm{Tri13})$。

例如 Quad7 的首树在深度 5 有一片旁叶和一条再向下六层的链。自然和在这一层给出 $(\omega\uparrow\uparrow 6)+1$，再向上四次取幂，得到 $\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 6)+1}}}}<\omega\uparrow\uparrow 11$。由系数条件可得

$$
 T(\text{Quad7})<F_{\omega\uparrow\uparrow 11}(10^8)
 <f_{\omega\uparrow\uparrow 11}(10^{24})<T(\text{Forest7x4}).
$$

从 $\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 6)+1}}}}}}<\omega\uparrow\uparrow 15$ 也可得 $T(\text{Forest7x4})<T(\text{Forest8x4})$。Carry7x4 在深度 10 处有两棵子树，对应 $\omega$ 和 $\omega\uparrow\uparrow 11$。于是 $\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 8)+1}}}}}}}}<\omega\uparrow\uparrow 20<\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{(\omega\uparrow\uparrow 11)+\omega}}}}}}}}}}<\omega\uparrow\uparrow 35$，得到中间的七态机同时胜过较早的八态机。另有 $\omega\uparrow\uparrow 4<\omega\uparrow\uparrow 23$ 给出两张 3×10 的严格比较。另外两项同格比较同样用 $\omega^{12}<\omega^{\omega^2}$ 和 $\omega^3+\omega^2+2<\omega^{12}+\omega^6$。小写 $f$ 使用平移 $f_\alpha(N)=F_\alpha(N-1)+1$。

### 3×7 新旧两张表

[Swing3x7](Swing3x7.txt) 走到第 13 轮末用了 1,545 步。此时 $h=23$，栏串为 $02110211021$，$s<10^8$。直接算得

$$
 A(V)=\omega^{\omega+2}\cdot2+\omega^{\omega+1}+\omega^2\cdot3
 < \omega^{\omega+2}\cdot3 .
$$

因此实际 $T<F_{\omega+2}^{\,3}(10^8)$。[Champions 的 3×7](https://wiki.bbchallenge.org/wiki/Champions) 给出的右端为 $f_{\omega+2}^{\,5}(f_\omega^{\,3}(124))$。其中上标 3 是迭代次数。仅 $F_2(123)$ 就大于 $10^8$，再用逐点比较、参数单调和平移即知 Wiki 所列右端大于本表上界。

**新表。** [Tail3x7](Tail3x7.txt) 在第 131 轮末的 $h=146$，已用 34,810 步，$s<10^9$。从串 $(220)^{23}2121$ 得到
$$
 A(V)=\omega^{\omega^2}\cdot23+\omega^{\omega\cdot2+2}+\omega^2\cdot23
 <\omega^{\omega^2}\cdot24.
$$
故 $T<F_{\omega^2}^{24}(10^9)$。结合[下界证明](columns.zh-CN.md)，新表的实际停机时间严格超过 Swing3x7 的上界，新下界也超过 Wiki 列出的数值。

### 4×6 的变长编码

在 [Gap4x6](Gap4x6.txt) 的逻辑入口取 $h=H$，即计入四格保护位的总宽。一个正步后，至多再删去 $H$ 个逻辑尾零。故 $H'\le2H+1$。正步的队长、补写次数和排空次数各不超过 $H$，每趟不超过 $2H+10$ 步。去掉一个逻辑尾零时队长正好为一，内层每趟只经过队首和右界，计入定位及回扫也只需 $20(2H+10)$ 步以内。合在一起仍满足第 1 节的平方界。最后两个保护位与过门也可在空串的预算内处理。

第 4 个物理轮末 $t=8583,\ H=52$，去掉保护位剩 $2^{19}$。故 $s<10^8$，$A(\alpha)=\omega^{\omega^{19}}$。结合[第 3.3 节](columns.zh-CN.md)的下界，
$$
 T(\mathrm{Column4x6})<F_{\omega^{11}}(10^8)
 < f_{\omega^{18}+\omega^3+1}(10^{24})<T(\mathrm{Gap4x6})<F_{\omega^{19}}(10^8).
$$

### 3×9 的三种控制器

[Forest3x9](Forest3x9.txt) 在第 2 轮后 $t=2149,\ h=22,\ s<10^8$。对 $00121012012$ 取自然和，有
$$
 A(\alpha)=\omega^{\omega+1}+\omega^\omega\cdot2+\omega^2
 <\omega^{\omega+1}\cdot2 .
$$
因此
$$
 T(\text{Forest3x9})<F_{\omega+1}^{\,2}(10^8)
 \le F_{\omega+2}(10^8)<f_{\omega^{22}}(10^{24})<T(\text{Column3x9}).
$$
对三列的 [Join3x9](Join3x9.txt) 令 $\beta=\omega^{\omega^2}$。由上表，两列的 $T(\text{Column3x9})<F_{\omega^{22}+1}(10^8)$，因此严格小于三列表的[下界](columns.zh-CN.md)。三列表第一轮后 $h=37$，栏串 003310033033 给出
$$
 A(\alpha)=\omega^{\beta+1}+\omega^\beta\cdot2+\omega^2\cdot5
 <\omega^{\beta+1}\cdot 2 .
$$
此时 $s<10^8$，故 $T(\text{Join3x9})<F_{\beta+1}^{\,2}(10^8)$。

此处只比较全空白启动。Forest3x9 还有固定表的任意层数输入。

## 3　固定控制器的一元输入

对 [forest_input.py](forest_input.py) 所列机器，用 $S_m$ 表示只有一条链的输入，按[森林机的约定](forest.zh-CN.md)取约定的初始宽度 $(b-1)(m-1)+1$。取 $n\ge2$，则

$$
 \boxed{F_{\varepsilon_0}(n)<T(S_{n+3})<F_{\varepsilon_0}(n+1)},\qquad
 T(S_m)<F_{\varepsilon_0}(n)\quad(2\le m\le n+2).
$$

所以在这些具体表和无额外燃料的单链编码中，限 $m\ge2$，$n+3$ 个顶点恰好够。这个最短性不涉及其他编码或控制器的最小状态数。

**先走一步的上界。** 取 $k\ge1$，$p=k+2$，从 $S_{p+1}$ 开始。第一轮只把末深度从 $p$ 减到 $p-1$。首个新增 O 恰好在旧 $h$，再下一个在 $h+b$，其间有一个 C。对 $b=2$ 的预置 C 表宽度增一，其他表增二。于是最底层是两个兄弟。此时
$$
 A(\alpha)=\alpha=(x\mapsto\omega^x)^{\circ (k+1)}(2)=\omega^\lambda,\qquad \lambda=(x\mapsto\omega^x)^{\circ k}(2),\qquad
 s_1<20\cdot10^4(2k+15)^2.
$$

有 $F_\lambda(k+1)\ge F_\omega(k+1)=F_{k+2}(k+1)\ge F_3(k+1)$。最后一步在 $k=1$ 是等号，$k\ge2$ 时也满足逐点比较。由于 $F_2(x)=(x+1)2^{x+1}-1$，$F_3(k+1)\ge F_2^3(k+1)>2^{2^{2^{k+2}}}$，后者已在 $k=1$ 大于 $s_1$ 的多项式上界，之后每步比该多项式增长更快。因此
$$
 T(S_{k+3})<F_\lambda(s_1)
 \le F_{\lambda+1}(k+1)
 \le F_{(x\mapsto\omega^x)^{\circ k}(k+2)}(k+1)
 = F_{\omega\uparrow\uparrow (k+1)}(k+1).
$$
这里 $\|\lambda+1\|=2\le k+1$，$(\omega\uparrow\uparrow (k+1))[k+1]=(x\mapsto\omega^x)^{\circ k}(k+2)$。取 $k=n$ 与 $k=n-1$，得到两条相邻的上界。

**其余更短链。** [脚本](forest_input.py) 逐格运行全部表的 $m=1,2$ 两个特例，除 Carry7x4、Carry8x4 的 $m=1$ 外均在 507 步内停机。两个例外分别是无限运行和 756 步后得到一条 34 顶点的链，见[森林机第 14、15 节](forest.zh-CN.md)。这也是上面给出统一结论时从两顶点算起的原因。Tri13 的单顶点输入初宽不足 5，不能套其通用收尾规则，实际用 507 步。两顶点用 102 步。若 $3\le m\le n+1$，初始 $\alpha=\omega\uparrow\uparrow (m-1)$，有 $A(\alpha)\le\omega^{\omega\uparrow\uparrow (n-1)}$。左乘 $\omega^2$ 不改其值。由第 1 节的逐点比较和 $F_{\omega\uparrow\uparrow (n-1)}(n)\ge F_\omega(n)>s_0$ 得
$$
 T(S_m)<F_{\omega\uparrow\uparrow (n-1)}(s_0)
 \le F_{(\omega\uparrow\uparrow (n-1))+1}(n)
 \le F_{\omega\uparrow\uparrow n}(n).
$$
此处 $s_0\le10^4(2n+11)^2$，有限系数的比较绰绰有余。所需下界由[增长证明第 2.3 节](growth.zh-CN.md)给出。
