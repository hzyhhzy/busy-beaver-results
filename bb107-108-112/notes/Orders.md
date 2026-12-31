# What keeping the final cell changes in the position order

[Notes](README.md) · [Finite comparison](KScan.md) · [Sentinel](Sentinel.md)

This argument concerns the mathematical OLS schedules. Assume that the row actions and the corrections below exist on unbounded positions as pointwise finite limits, preserve the stated table identities and act by strictly increasing maps. For statements about ordinals assume the resulting direct limits are well-ordered. These hypotheses separate the order calculation from the question of whether a particular blank-tape machine halts.

## The position order

Give each active or future cell the initial value 3. A cell receives every read to its left, even before its own first read. A schedule is *fair* if each cell is read infinitely often, using finitely many reads per round from left to right. Continue the schedule even after a chosen main value would have exited.

At level $t$ put one copy of the natural numbers. If the product of the actions in round $t$ is $D_t$, identify position $i$ there with $D_t(i)$ at level $t+1$. Compare any two representatives by moving them to a common later level. Write $[t,i]$ for the resulting point. The transition maps here do **not** include the final decrement of the numerical algorithm. That decrement is a descent in the order.

For a countable ordinal $\alpha$ of cells, write $O_\alpha$ for the order type. The usual growing list of OLS has $\omega$ cells in the continued schedule. A new copy of the updated last cell has precisely the history of the next dormant cell. Keeping one permanent last cell and inserting copies on its left instead gives $\omega+1$. The last cell updates only itself and the output, so copying the penultimate cell after the round gives the correct history for the next dormant cell immediately before the last.

## Independence of the fair schedule

Use the ordered corrections of [the single-read comparison](KScan.md#matching-a-single-read) with OLS on both sides. Split each round into successive reads. To match the next source read at cell $i$, let the target continue until it reads $i$. On waiting steps the source does nothing and the target read itself is the new left factor $F$. At a synchronous read the OLS factorization provides $F$. Fairness makes each waiting interval finite.

At the terminal cut the correction after each matched read satisfies $QM=M'P$, where $P$ and $Q$ are the source and target actions. The corrections therefore induce a strictly increasing map of the direct limits. Both matched time sequences are cofinal. The initial correction is the identity, so the map fixes the initial position representatives. Interchanging the two fair schedules gives equality of order types and of the ranks of initial positions. In the case of no working cells take $O_0=\omega$.

## A precise initial segment

Append one permanent last cell after all the old actions in each round. The old round products $D_t$ remain unchanged. Put $P_0$ equal to the identity and $P_{t+1}=D_tP_t$. In the notation of the [OLS calculation](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md), let $L=2$, $J=1$, and define the last cell's successive histories by

$$
 T_0=L,\qquad K_t=D_tT_t,\qquad
 T_{t+1}=e(K_t)K_t,\qquad e(K)=(K\star J)\star(K-1).
$$

The representative of $[0,2]$ in the enlarged order at level $t$ is $h_t=T_t(1)$ because $L(1)=2$. The last action has first moved position $D_t(h_t)$.

Write $P=D_t$, $Q=D_{t+1}$ and $W=QPT_t$. By [pairing two complete scans](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md#4-pairing-two-complete-scans), the combined last action $e(K_{t+1})(Q\star e(K_t))$ has right factor $(W\star J)\star(WJ)$. As $WJ=(W\star J)W$, its right factors include $(W\star J)\star(W\star J)=W\star L$. Thus $(W\star L)W=WL$ gives

$$
 T_{t+2}=F QP T_t L
$$

for some extra left factor $F$. The position inequalities can equivalently be established in finite tables and then passed to a large enough order for each fixed calculation. By induction, moving each old extra factor to the left with $AB=(A\star B)A$, we get

$$
 h_{2u}\ \ge\ P_{2u}\big(L^{u+1}(1)\big).
$$

Here powers are iterated composition. The argument of $P_{2u}$ increases without bound because $L$ first moves position 1. Any old point represented by $i$ at level $m$ therefore satisfies, at a sufficiently late even level,

$$
 D_{2u-1}\cdots D_m(i)\ \le\ P_{2u}(i)
 \ <\ P_{2u}\big(L^{u+1}(1)\big)\ \le\ h_{2u}.
$$

The first inequality uses $P_m(i)\ge i$. Whenever a representative is below $h_t$, its old image is below $D_t(h_t)$, so the added last read fixes that image. From then on both systems give it identical representatives. This embeds the old order into the open initial segment below $[0,2]$. Every point below the cut has a representative below $h_t$ at some common level and therefore comes from an old point. Consequently

$$
 \operatorname{rank}_{O_{\alpha+1}}[0,2]=O_\alpha.
$$

In particular the whole ordinary OLS position order occurs strictly below the initial position 2 in the Sentinel schedule. This explains why the position-3 simulation is worth studying. A statement about an order type alone supplies no estimate for the resources available at a particular finite table order.
