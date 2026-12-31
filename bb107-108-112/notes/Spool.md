# What survives in a single OLS(3) computation

> [Status and dependencies](README.md) · Paper argument for the mathematical OLS trial at position 3. See [the controller](../machines.md) for the actual pilot and the remaining tape obligations.

[OLS rule and paired reads](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md) · [One-row interpretation](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/one-row.md)

Write $J=1$, $L=J\star J=2$, $D=L\star J=3$, $B=D\star J=4$. Juxtaposition denotes composition, with the rightmost factor acting first. The orbit $c_i=J^i(0)$ is evaluated on trailing-zero positions. An order-$m$ table acts strictly increasingly below saturation at $m$. Thus $c_1=1,c_2=2,c_3=4$ in the orders used below.

**Finite reserve.** Assume $m=\mathrm{OLS}(3)$ exists. For $k\ge1,\ h\ge2$ with

$$
                     2(k+h)\le c_4-6
$$

the orbit through $c_{k+h+5}$ is unsaturated in order $m$. In this table, start with $k$ fresh rows 1 and any position $1\le x\le c_h$. At each round choose any subset of the cells in their original order, reading each selected cell once, with either its square or its full action. Every such schedule succeeds. A selected action affects the cell itself, all later cells and the position. Cells never need to be added, though a dormant suffix can be activated one at a time. In particular, writing $P_k$ for the first successful order of the always-full schedule,

$$
                    m\ge P_k(c_h),\qquad m>c_{k+h+5}.
$$

All simulated columns in this comparison must be allocated before the simulation starts.

## 1. Initial reserve

In a history $K$ the row is $a=K\star J=K+1$. The OLS, square and full actions are

$$
 e(K)=a\star(K-1),\qquad S(K)=K\star L,\qquad U(K)=a\star(KJ).
$$

Each action left-composes the affected histories. Histories start at $L$ for OLS. We may include unboundedly many dormant cells on the right, all receiving the terminal history. The first round reads two cells.

The small position values
$D(0)=2,\ D(1)=3,\ D(2)=4,\ B(1)=1,\ B(2)=3,\ B(3)=4$
can all be read at order five. In particular, successful order $m$ is at least five since the first OLS action is $B$ and the input position is 3. Also $B(4)=c_4$. Indeed $LJ=J^2$, $DJ^2=J^3$ and $BJ^3=J^4$ by the braid identity $(p\star q)p=pq$.

When the second cell acts, write

$$
             K=BL,\quad A=K\star J=B\star D,\quad
             e=e(K),\quad e_0=A\star(BJ).
$$

The predecessor lemma in the OLS proof gives $BJ=B(L-1)\mid K-1$ since $\nu B=2>\nu L=1$. Here $X\mid Y$ means $Y=FX$ for some left factor $F$. Hence $e=F e_0$.

On positions, $K(1)=3$ and
$A(0)=3,\ A(1)=4,\ A(3)=c_4$ since $AB=BD$. Moreover $(K-1)(0)=1$ because $K\equiv2\bmod4$. Therefore

$$
       e(3)=A(1)=4,\qquad
       e(4)\ge e_0(4)=A(BJ(1))=A(3)=c_4.
$$

Success implies $c_4<m$, so this orbit value is genuine. Set $T=e_0 K$, and let the true terminal history be $\widehat T=eK=FT$. After the first subtraction the actual position $z_0$ satisfies

$$
                   z_0=e(4)-1\ge\widehat T(1)+c_4-5.       \tag{1}
$$

Here $\widehat T(1)=e(3)=4$. The gap in (1) applies to the actual terminal history, including the factor $F$.

## 2. A normalized comparison history

We have $KJ^2=J^4$, $AJ^4=J^5$, so that

$$
               e_0J^5=e_0AJ^4=A(BJ)J^4=AJ^6=J^7,
               \qquad TJ^3=J^7.
$$

Thus for $T_i=TL^i$,

$$
                         T_iJ=J^{i+5}\qquad(i\ge2).         \tag{2}
$$

The fact $T$ is a comparison history rather than the actual terminal history is useful for exact normalization.

## 3. Accumulating the reserve

Set $u=k+h$. Group the next $2u$ physical OLS scans into $u$ pairs. The paired-read lemma in the OLS proof says that the effect of two scans on individual histories, with the left sides of both scans already grouped, contains a full read on the current grouped history as a right factor. A cell appearing only on the second scan can be treated as an extra action. The same lemma works with square reads since $S(R)\mid U(R)$ for any history $R$. In fact $R\star J\mid RJ$ and $S(R)=(R\star J)\star(R\star J)$.

Compare the grouped scans on cells numbered $1,2,\ldots$ with histories initially $T$ and common correction $F$. Ignore physical cell 0 as an extra action. For pair $i=0,\ldots,u-1$ select only cell $i+2$ and use a square there. The physical pair has at least $2i+3$ cells on its first pass, with indices starting at zero. The comparison square sends $T_i$ to $(T_i\star L)T_i=T_{i+1}$. Cell $i+1$ retains $T_i$.

Ordered correction gives actual histories $M_{i+1}T_i$ at these retained cells and $M_*T_u$ at the terminal cut after the $u$ pairs. The corrections $M_1,\ldots,M_u,M_*$ are successive left multiples. To recall the local argument, if the comparison action is $r$ at cell $i$ and the actual grouped action is $\widehat r=G(M_i\star r)$, put $M'_j=(\widehat r\star D_{j,i})G M_i$ whenever $M_j=D_{j,i}M_i$ for $j\ge i$. This gives $\widehat r M_j=M'_j r$. Earlier corrections stay fixed. The factorization applies also to full reads because $M_i\star U(R)\mid U(M_i R)$, and to omitted reads by taking $r=0$.

There is no need to estimate the two separate subtractions through a grouped comparison at this stage. Whenever the true terminal history is $N$, the current position $z\ge N(1)$ and the next physical scan acts by $C$, one has

$$
                 C(z)-1-(CN)(1)\ge z-N(1)-1.
$$

Indeed the true computation succeeds and therefore has no saturated action. By (1) it stays positive for all $2u$ scans. At their end (2) gives

$$
                     z_u\ge M_*(c_{u+5})+1.               \tag{3}
$$

In particular $c_{u+5}$ is unsaturated.

## 4. Spending the reserve

Use the retained cells with histories $M_{i+1}T_i$ for $2\le i\le k+1$ as the $k$ corrected copies of fresh identity histories. Their initial corrections are these very histories. They are ordered by left divisibility, since $T_{i+1}$ is a left multiple of $T_i$, and $M_j$ are likewise ordered. Take $M=M_*T_{k+1}$ as the terminal correction, which is a left multiple of the last cell correction. The terminal correction need only control positions. By (2),

$$
                 M(c_h)=M_*(c_{k+h+5})< z_u .
$$

Continue with one pair of physical scans for each fresh scan. At the start suppose the physical position $z$ satisfies $z\ge M(x)+1$ for fresh $x>0$. If the two physical scans act by $P,Q$ and the fresh scan by $C$, then ordered correction gives $QPM=M'C$, where the updated terminal correction $M'$ retains $L$ as a right factor. Thus

$$
 \begin{aligned}
                  P(z)-1&\ge P(M(x))>0,\\
          Q(P(z)-1)-1&\ge M'(C(x))-1\ge M'(C(x)-1)+1.
 \end{aligned}
$$

The last inequality uses the minimum-gap lemma for $L$. All right-hand side evaluations before subtraction are unsaturated by comparison with the actual successful computation. The actual position cannot run out while the fresh one is positive. This proves the finite reserve theorem.

The comparison has to reserve all $k$ cells at once. The [permanent last cell](Sentinel.md) changes this part of the argument.
