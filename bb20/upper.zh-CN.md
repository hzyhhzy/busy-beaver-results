# 这台 20 态机在四层 ω 处能取多大的输入

本文只估计 [root-20](./root-20.bbchallenge.txt) 从空白带开始的实际停机步数 $T$。记停机时的 1 数为 $U$。采用[下界证明](./README.zh-CN.md)的约定，$\theta_0=1$，$\theta_{i+1}=\omega^{\theta_i}$，$\varepsilon_0[n]=\theta_n$。基本列将末尾一份 $\omega^{\delta+1}$ 换成 $n+1$ 份 $\omega^\delta$，极限指数则递归取基本列。

**结论。** 令 $\theta_4=\omega^{\omega^{\omega^\omega}}$。则

$$
\boxed{F_{\theta_4}(1)<U\le T<F_{\theta_4}(2).}
$$

因此对这台机器，四层 $\omega$ 的最大可取自然数输入恰为 1。另外有 $F_{\varepsilon_0}(3)<U\le T<F_{\varepsilon_0}(4)$。这些上界不限制其他 20 态机，也不构成 $BB(20)$ 的上界。

能把估计做得更细。沿用前两棵树对应的下标

$$
\alpha=\omega^{\omega^{\omega^2+1}+1},\qquad
\beta=\omega^{\omega^{\omega+2}+1},\qquad
\theta_3=\omega^{\omega^\omega}.
$$

则有

$$
 F_\alpha(F_\beta(10\uparrow\uparrow9))< U\le T
 < F_\alpha(F_\beta(F_{\theta_3}(10^6))).
$$

左侧已在[下界证明第 3 节](./README.zh-CN.md)证明。下文给出右侧，证明把匹配、来回扫描、复制和收尾用掉的二进制步骤全部算在内。

## 1. 固定参数下怎样比较序数下标

对 Cantor 正规形中的每个系数取最大值，将指数内部的系数也递归算入，记所得范数为 $N(\xi)$，并令 $N(0)=0$。固定 $n\ge1$，用 $\xi\preceq_n\zeta$ 表示从 $\zeta$ 出发，每次取前驱或第 $n$ 项基本列，可以经有限步到达 $\xi$，允许零步。

所用的逐点序与系数范数可参阅 [Schmitz 第 3.2.3–3.2.4 节](https://lsv.ens-paris-saclay.fr/Publis/PAPERS/PDF/schmitz-rp14.pdf#page=10)。为明确参数取法，以下直接给出所需证明。

**比较引理。** 若 $\xi<\zeta$ 且 $N(\xi)\le n$，则 $\xi\preceq_n\zeta$。

先证对极限 $\lambda$，$\xi<\lambda$ 且 $N(\xi)\le n$ 蕴含 $\xi<\lambda[n]$。拆出末尾一份 $\lambda=\gamma+\omega^\delta$。若 $\xi\le\gamma$ 则已得证。否则 $\xi=\gamma+\tau$，其中 $0<\tau<\omega^\delta$，而且 $\tau$ 的最高指数 $\nu$ 满足 $\nu<\delta$。

* 若 $\delta=\eta+1$，则 $\nu\le\eta$，而 $\omega^\eta$ 的系数至多为 $n$，故 $\tau<\omega^\eta(n+1)$。
* 若 $\delta$ 是极限，对较小的极限序数 $\delta$ 用归纳假设，得 $\nu<\delta[n]$，故 $\tau<\omega^{\delta[n]}$。

所以向下走时不会越过 $\xi$。每步严格下降，必在有限步内到达 $\xi$。

定义 $H_0(x)=x$，$H_{\xi+1}(x)=H_\xi(x+1)$，$H_\lambda(x)=H_{\lambda[x]}(x)$。这些函数在正整数上严格递增，且

$$
 \xi\preceq_n\zeta\quad\Longrightarrow\quad
 H_\xi(n)\le H_\zeta(n),\qquad F_\xi(n)\le F_\zeta(n).
$$

简证如下。按下标归纳，后继取前驱时由较低层对输入的单调性可比较 Hardy 值，极限步保持函数值。证明极限层输入递增时，用 $\lambda[n]\preceq_{n+1}\lambda[n+1]$。末指数是后继时删去多出的一份即可。末指数是极限时在指数内递归，指数的前驱步可通过先展开再只留一份来实现。于是

$$
 H_{\lambda[n+1]}(n+1)\ge H_{\lambda[n]}(n+1)>H_{\lambda[n]}(n).
$$

若 $\xi+\zeta$ 是正规形直接拼接，允许边界等指数合并，则 $H_{\xi+\zeta}=H_\xi\circ H_\zeta$，因为计算先消耗右边那段。由此归纳得 $H_{\omega^\delta}=F_\delta$。同样的指数提升给出上述 $F$ 的逐点比较。以下各处均使用有条件的比较，不假设对任意两个序数下标逐点单调。

## 2. 给每轮二进制运行留足预算

在一个轮首记森林为 $P$，顶点数为 $m$，宽度为 $h$，已经运行的步数为 $t$。给树赋值为 $\omega$ 的幂，指数为孩子的自然和，给森林赋值为各根的自然和，记为 $\rho(P)$。空森林取值 0。下一轮的量用撇号标记。

由[通用证明第 1 节](forest.zh-CN.md)，每轮 $\rho'<\rho$。两孤立根合并停机时可一步转到空森林。若最右叶深度为 $d$，则数据长度 $L=2m-2-d\ge m-1$，故 $m\le h$。若父块有 $b$ 个顶点，续串周期为 $2b$ 且必含开括号，所以

$$
 h\le h'\le h+2b\le3h.
$$

删根时 $h'=h$。森林值的任何系数都不超过顶点数，因而 $N(\rho')\le h'$。

现在将一轮的全部二进制动作计入。若以首个数据双格为位置 0，左端只需访问左邻 $-1$，右端最远写到新宽度处。P 在新空白处补 C 时，F 还要检查右邻，而之后第一次未写的 O 必在该右邻或更远处。各双格动作在离开前只访问本双格，左右两端各多留若干空白格就覆盖了所有中间动作。故本轮访问的区间至多有

$$
 s=2h'+16
$$

个二进制带格。区间外纸带不变。机器确定且已经证明停机，运行途中不可能重复同一个完整配置。计入 20 个工作状态、磁头位置和带内容，得到

$$
 t'-t\le20s\,2^s.
$$

取整数预算 $n\ge t+32h+100$。每过一轮，把证明中的预算更新为

$$
 n'=F_2(n)=(n+1)2^{n+1}-1.
$$

由 $s\le6h+16\le n/4$ 及 $n\ge100$，

$$
 t'+32h'+100\le 3n+5n\,2^{n/4}<n'.
$$

所以整个过程中预算一直严格覆盖已用步数。这个预算只用于上界，机器无需存储它。

## 3. 用一个 Hardy 值覆盖全部后续运行

考虑量 $H_{\omega^2\cdot\rho}(n)$。这里 $\omega^2$ 乘在左边。关键是每下降一次森林序数，都能留出一个 $\omega^2$ 支付上节的预算增长。

令 $\xi=\omega^2\cdot(\rho'+1)$。有

$$
 \xi\le\omega^2\cdot\rho,\qquad N(\xi)\le h'+3\le n .
$$

事实上，先加一使最大系数至多增加 1。左乘 $\omega^2$ 把每个指数 $\nu$ 换为 $2+\nu$，有限指数增加 2，无限指数不变。比较引理和正规形拼接给出

$$
\begin{aligned}
 H_{\omega^2\cdot\rho}(n)
 &\ge H_{\omega^2\cdot\rho'+\omega^2}(n)\\
 &=H_{\omega^2\cdot\rho'}(F_2(n))
 =H_{\omega^2\cdot\rho'}(n').
\end{aligned}
$$

于是这个量逐轮不增。在停机时森林为空，Hardy 值就是最后的预算，大于总步数 $T$。这里同时控制了展开次数和每次展开所需的时间。

## 4. 代入空白带的第 200 轮

[核查程序](./verify.py)从全零带直接回放，200 轮后 $t=186445$，$h=178$，$m=89$，可取 $n=10^6$。此时前两棵树分别为 $01234432$ 和 $01234332$，剩余森林中的最大深度恰为 3。因此

$$
 \rho=\omega^\alpha+\omega^\beta+\eta,\qquad
 \eta<\omega^{\theta_3}.
$$

最后一个不等式可逐层看出。剩余森林中深度 3 的顶点全是叶，深度 2 的每棵子树值小于 $\omega^\omega$，深度 1 的每棵子树值小于 $\theta_3$，各根值小于 $\omega^{\theta_3}$。有限自然和保持这些界。

左乘 $\omega^2$ 不改变最前面的两个主项，且 $\omega^2\eta<\omega^{\theta_3}$。又 $N(\omega^2\rho)\le178+2<10^6$。再次用比较引理，再将右侧的三个主项按正规形拼接，得到

$$
 T<H_{\omega^2\rho}(10^6)
 \le H_{\omega^\alpha+\omega^\beta+\omega^{\theta_3}}(10^6)
 =F_\alpha(F_\beta(F_{\theta_3}(10^6))).
$$

## 5. 为什么四层 ω 的输入 2 已经太大

$\theta_3+1<\beta$，$\beta+1<\alpha$，$\alpha+1<\theta_4$。三个左侧下标的递归最大系数都不超过 2，所以每一次都能在输入 2 处用比较引理。下式中上标表示函数迭代。

$$
 F_{\theta_3}^2(2)\ge F_2^2(2)=402653183>10^6.
$$

于是

$$
 F_{\theta_3}(10^6)< F_{\theta_3}^3(2)
 =F_{\theta_3+1}(2)\le F_\beta(2).
$$

代回上节的结果，依次得到

$$
\begin{aligned}
 T&< F_\alpha(F_\beta^2(2))\\
  &< F_\alpha(F_{\beta+1}(2))\\
  &\le F_\alpha^2(2)<F_{\alpha+1}(2)\le F_{\theta_4}(2).
\end{aligned}
$$

另一方面，前六个顶点给出的下界是 $U>F_{\theta_4[1]}(10^{10^{10}})$，而 $F_{\theta_4}(1)=F_{\theta_4[1]}(1)$。这就证明了开头的夹逼。

最后，前五个顶点直接给出 $U>F_{\theta_3}(10^{10^{10}})>F_{\theta_3}(3)$，而 $F_{\theta_4}(2)<F_{\theta_4}(4)$。按 $\varepsilon_0[n]=\theta_n$，这就给出 $F_{\varepsilon_0}(3)<U\le T<F_{\varepsilon_0}(4)$。
