# 一个 4-huge 基数足以推出四台机器的运行时间超过 $q(16)$

在 ZFC 加一个 4-huge 基数的假设下，[5 态 6 色、4 态 7 色](bridge.zh-CN.md)、[4 态 8 色](cascade.zh-CN.md)和 [3 态 10 色](lower.zh-CN.md)都停机，且首次成功的表阶均严格大于 $q(16)$。这是纸面论证，未作 Lean 形式化，也没有证明 4-huge 是最弱充分条件。

下文沿用[相邻区间证明](q16-q17.zh-CN.md)的记号。此处使用[短定义域成员迹](short-traces.zh-CN.md)第 6、7 节，只需在截断前保留比较所需的序数值。关于 $q(17)$ 的严格上界见原来的 I3 证明。

## 一个足够高的截断

用 4-huge 测度取超幂 $j:V\to M$，令 $\kappa_i=j^i(\operatorname{crit}j)$，$\lambda=\kappa_4$。$M$ 对 $\lambda$ 序列封闭。测度约定见 [Hu，定义 14.1](https://hexagonmath.org/pdf/2612.03816v1#page=39)。令 $N=V_{j(\lambda)}^M$，取

$$
\sup_{\xi<\kappa_3}j(\xi)<\beta<\alpha<\lambda,\qquad
V_\beta,V_\alpha\prec V_\lambda,\qquad
\operatorname{cf}(\alpha)=\operatorname{cf}(\beta)=\omega_1 .
$$

这里左端指 $\sup_{\xi<\kappa_3}j(\xi)$，严格小于正则的 $\lambda$。两高度由秩反射和取长 $\omega_1$ 的连续极限得到。$V_\lambda\prec N$ 由 $V_{\kappa_0}\prec V_{\kappa_1}$ 的逐次转移得到。$N$ 对可数序列封闭。置 $\Gamma=j(\beta)$，则 $V_\alpha\prec V_\Gamma^N\prec j(V_\alpha)\prec N$，且 $j\restriction V_\alpha\in N$，因为其图的大小小于 $\lambda$ 且秩小于 $j(\lambda)$。它把 $\beta$ 送到截断高度 $\Gamma$，从而给出短实现。这里 $\Gamma$ 的共尾性在 $M$ 内为 $\omega_1$，在背景中也不可数，因为 $M$ 对可数序列封闭。

令 $J_1=j,\ J_{i+1}=J_i\cdot j$，点号表示迹的乘法。在该实现生成的有限表 $A_m$ 中以 $j,J_i$ 表示截断序数作用。高度 $\Gamma$ 是饱和值。若 $a(x)<\Gamma$，则 $(a\cdot b)(a(x))=a(b(x))$，允许右端饱和。写 $\bar b(x)=\sup_{\xi<x}b(\xi)$。若 $x$ 是极限且 $a(x),a(\bar b(x))<\Gamma$，则 $\overline{a\cdot b}(a(x))=a(\bar b(x))$。以下每次使用后一个公式都要先有右边的界。

[有限核验](q16_q17.py)中的低表数据给 $\gamma_0=\kappa_0,\gamma_1=\kappa_1,\gamma_2=\kappa_2,\gamma_4=\kappa_3$，且 $\gamma_{q(5)-1}=\kappa_4<\Gamma$。由于 $1\star_{20}16=0$，投影保证 $m>20$。故 $\gamma_{16}<\kappa_4$。以下不预设 $\gamma_{16}<\beta$。

## 先证明所有机器停机

令 $s=\bar j(\kappa_1)$、$\sigma_2=\bar j(\kappa_2)$、$w=J_2(s)$。正则性给 $s<\kappa_2,\ \sigma_2<\kappa_3$。尤其 $j^2(s)<\sup_{\xi<\kappa_3}j(\xi)<\beta$，故 $j^3(s)<\Gamma$。

对 $x<\kappa_3$ 有 $J_2(x)\le j(x)$。取使 $x<j(y)$ 的最小 $y\le\kappa_2$。把 $j\restriction y$ 的值均不超过 $x$ 这一有界断言沿 $j$ 转移。该限制的图及 $x$ 都在 $V_\alpha$，且 $j(x)<\Gamma$，故截断后仍给出所需比较。由 $J_3(J_2(x))=j^2(x)$ 及 $J_4(J_3(x))=J_3(j(x))$，取 $x=s$ 得

$$
J_3(j(s))\ge j^2(s),\qquad
J_4(j^2(s))\le J_4(J_3(j(s)))=J_3(j^2(s))=j^3(s).
$$

中间 $J_3(j(s))<\Gamma$ 因 $j(s)<\kappa_3$ 且 $J_3(\kappa_3)=\kappa_4$。末项用 $J_2(j(s))=j^2(s)$。

置 $t=J_5\cdot J_6,\ p=t\cdot J_5$。低点恒等式给 $J_5(\kappa_1)=J_6(\kappa_1)=\gamma_3$，$J_5(\gamma_3)=t(\gamma_3)=\kappa_4$。由 $J_4(s)=s$，

$$
J_5(s)=J_4(j(s))<\kappa_4,\quad
J_5(J_5(s))=J_4(j^2(s))<\Gamma .
$$

因此可以先在 $\kappa_1$ 再在 $\gamma_3$ 转移上确界，得
$\bar J_6(\gamma_3)=J_5(s)$ 和 $\bar t(\kappa_4)=J_5(J_5(s))$。
又 $\bar J_5(\gamma_3)<\kappa_4$，因为 $\kappa_4$ 正则。所以 $t(\bar J_5(\gamma_3))<\Gamma$，最后一次转移合法，给出

$$
p(\gamma_3)<\bar p(\kappa_4)=t(\bar J_5(\gamma_3))<\bar t(\kappa_4)<\Gamma .
$$

这已经保证 4 态 8 色机成功。按[有限表的严格排序](lower.zh-CN.md)，另外三台也成功，最早的端点对应 $J_5(J_6(\kappa_2))$。

## 下界

令 $u=\bar j(s),v=J_3(s)$。在 $\kappa_1$ 以下 $J_3=j^2$，因为 $J_2$ 固定该段。因此 $u=\bar J_3(\kappa_1)<\gamma_3$。严格性来自 $J_3$ 把 $\kappa_1$ 的正则性转移到 $\gamma_3$，其传递目标包含 $V_\Gamma^N$，所以长度 $\kappa_1$ 的反例共尾序列不可能存在。上确界公式给

$$
\gamma_3<v<w=\bar J_3(\kappa_2)<j(s)=\bar J_2(\kappa_2)<\kappa_3 .
$$

由于 $J_4(\kappa_3)=\kappa_4$，$J_4(u)$ 未饱和。沿 $J_4$ 转移 $\bar J_3(\kappa_1)$，用 $J_4$ 逐点固定 $\kappa_1$ 以下以及 $J_4\circ J_3=J_3\circ j$ 在该段成立，得 $J_4(u)=\bar J_3(s)\le v$。同样 $J_3(v)<\bar J_3(w)=J_2(u)\le j(u)$ 和 $J_2(w)<\bar J_2(j(s))=j(u)<j(v)$。这里 $u<\kappa_3$，两个上确界右边均未饱和。又 $J_6(\kappa_2)>\kappa_3$，由已证最早端点未饱和，可严格比较

$$
J_5(J_6(\kappa_2))>J_5(j(s))>J_4(j(u))>J_3(j(v))>J_3(J_2(w))=j^2(w).
$$

为得 $j(w)>\gamma_{15}$，用 $\bar J_3(\kappa_2)=w$ 及 $1\star_{16}3=14$、$J_{14}(\kappa_3)=\gamma_{16}$，得 $j(w)=\bar J_{14}(\kappa_3)>J_{14}(w)$。再沿 $J_{14}$ 转移 $w$，此处 $J_{14}(w)<\gamma_{16}$。由 $14\star_{16}3=255$ 和 $J_{255}(\gamma_7)=\gamma_{15}$，

$$
J_{14}(w)=\overline{J_{14}\cdot J_3}(\gamma_8)>
(J_{14}\cdot J_3)(\gamma_7)=\gamma_{15}.
$$

故 $j(\gamma_{15})<j^2(w)<\Gamma$。有限表首次非零阶为对应临界下标加一，从而四台均严格超过 $q(16)$。整个下界和停机论证均未要求先有 $q(17)$。
