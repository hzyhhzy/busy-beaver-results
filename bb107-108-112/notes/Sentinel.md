# Keeping the final cell and cloning the one before it

> [Status and dependencies](README.md) · Paper argument for the mathematical scan. The uniform comparison for short I1 proofs remains open.

[OLS comparison](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md) · [I0 upper bound](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols-upper.md) · [First OLS scan](Spool.md) · [Proof comparison](Transfer.md)

**Sentinel** uses the OLS read with a different duplication rule. Begin with one ordinary cell and one final cell, both 3, at main position **3**. At the end of every round duplicate the updated penultimate cell immediately before the updated final cell. Thus the last cell stays last for the entire computation.

For each table independently the rule reads a cell $a$ by acting on it and everything to its right by $a\star(a-2)$. The main position undergoes the same position action. A saturation rejects the trial, and after the scan the ordinary decrement is applied. Reaching position zero by this decrement wins. The same statements below hold from any main position at least 3.

## 1. Fixed-input theorem

Let $m$ be a successful table order and $c_j=J^j(0)$, $J=1$, in its position algebra. For every $u\ge2$ such that $2u\le c_4-6$,

* $c_{u+1}<m$,
* the ordinary full mark-1 BLTY schedule wins in the same table at every position through $c_{u+1}$,
* the entire [one-row stream](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/one-row.md), with preliminary $J^2$ and the two preparation squares at every birth, wins there at every position through $c_{u-1}$.

The stream has no upper bound on the number of future births. This feature is essential. In the [earlier finite reserve](Spool.md) all the columns that could be activated had to be paid for from $c_4$ as well.

### Notation

Juxtaposition denotes composition. Write $L=2$, and $A\mid B$ when $B=FA$ for some left factor. Histories include the seed $L$. A cell with history $K$ reads the value $a=K\star J=K+1$. Its action is $e(K)=a\star(K-1)$. A square at history $K$ acts by $S(K)=K\star L$ and a full mark-1 read acts by $U(K)=(K\star J)\star(KJ)$.

Let $G_t$ denote the product of the first $t$ **ordinary** scans with the seed $L$ on the right, omitting in each scan only its final action. This is the history at the cut just before the last cell. Write $T_t$ for the actual history of the final cell after the same $t$ scans, and $z_t$ for the actual remaining position. In particular $G_0=T_0=L$. The ordinary cells are independent of the final actions.

### A gap after one round

Both schemes perform precisely the same first scan. By [the initial calculation](Spool.md#1-initial-reserve), a success forces $c_4<m$ and

$$
              z_1\ge T_1(1)+c_4-5.
$$

This calculation uses the values before the first duplication. The larger starting positions follow by monotonicity. Also $G_1\mid T_1$.

At every further physical scan the actual position and $T_t(1)$ receive the same scan action, followed by a subtraction on the position alone. Strict increase before saturation shows $z_{t+1}-T_{t+1}(1)\ge z_t-T_t(1)-1$ as long as the gap is nonnegative. A successful computation therefore lasts past the first $1+2u$ rounds and

$$
                   z_{1+2u}\ge T_{1+2u}(1)+1.
$$

### One permanent cell supplies the reserve

For any pair of consecutive scans, let $P,Q$ be their products on ordinary cells only. They include any ordinary birth in the second scan. Apply [OLS §4](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md#4-pairing-two-complete-scans) at the permanent final cell. That calculation allows arbitrary left prefixes $P,Q$ of critical positions at least two. The grouped local action has $U(QPT_t)$ and hence $S(QPT_t)$ as right factors. In particular

$$
                  G_{t+2}=QP G_t,\qquad
                  T_{t+2}=F\,QP T_t L
$$

for some $F$, using $(K\star L)K=KL$. Induction gives

$$
                  G_{1+2u}L^u\mid T_{1+2u}.
$$

For the induction step move the previous left factor through $QP$ by the braid identity. Consequently

$$
             z_{1+2u}\ge G_{1+2u}(c_{u+1})+1,
$$

since $L^u(1)=c_{u+1}$. All these evaluations are unsaturated by the gap argument.

### Resume growing without bound

Take the first two ordinary cells as corrected copies of two fresh identity histories. Use every further ordinary cell already present as a dormant copy. The correcting factors are their actual histories and, at the terminal cut, $G_{1+2u}$. They are ordered by left divisibility, every one has $L$ as a right factor, and the position comparison has the one unit needed to pay for pairs of physical subtractions.

Use [OLS §§5–6](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md#5-matching-histories-and-decrements) on the ordinary cells from now on. At every physical round there is an additional action of the permanent final cell. These additional actions do not change any ordinary cell. They can also be omitted on the position side, since each is nondecreasing above the identity, and success of the actual trial excludes premature saturation or stopping of the larger position. Thus the ordinary two-scan comparison applies with the same correction and spacing invariant. The physical ordinary block grows by two cells per grouped round, and the comparison needs only one fresh copy. This proves the first two conclusions. For the third, use $J^2(c_{u-1})=c_{u+1}$ and the usual weaker-square comparison.

## 2. Finite trials and the role of the last cell

A finite trial terminates. All histories at a cut are left multiples of earlier ones, including the final cut. The first ordinary threshold grows strictly until it reaches the cap. From then on all actions are identity, and the position decreases to zero unless an earlier saturation has rejected the trial.

The [ordinary OLS upper argument](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols-upper.md#5-reverse-realization) under I0 applies with its insertion order extended by one final block. First insert all ordinary cells in increasing order of column and within a column in increasing order of time. After this entire order, insert the final cell in increasing order of time. Its history in every earlier round is now the complete product, as required. At each limit each coordinate has changed only in the finitely many earlier rounds. No additional expression or reflection principle occurs. The seed and the projection proof are unchanged.

For the proposed application choose $u=\lfloor(c_4-6)/2\rfloor$ when this is at least 2. The [finite interpretation](Finite-interface.md) only uses an initial interval of successful stream inputs. The present calculation can supply that interval up to $c_{u-1}$. The [transfer note](Transfer.md) explains the remaining requirements for a comparison with programs having short I1 proofs.
