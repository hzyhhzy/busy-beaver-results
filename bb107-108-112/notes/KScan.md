# What a successful OLS trial tells us about KScan

[Notes](README.md) · [107-state machine](../kscan107/machine.tm) · [Finite rules](../machines.md) · [OLS lemmas](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md)

This is a pencil-and-paper comparison of the mathematical scans in one finite table. Fix an input position $n$ and a table of order $s>n$. Start both sequences with cells $3,3$ and copy the updated last cell at the end of each scan.

**If OLS wins in this table, KScan wins in it no later.** In fact one can choose either read separately at each cell, as a function of the past. This gives an upper comparison for KScan. It leaves open the reverse comparison and an I1 lower bound for the 107-state machine.

## Histories

Write $J=1$, $L=J\star J=2$, and use juxtaposition for composition, rightmost first. A row $A$ acts on positions by $A(i)=\nu_s(A\star 2^i)$, with saturation at $s$. Write $X\mid Y$ if $Y=BX$ for a row $B$. We use the table identities $AB=(A\star B)A$ and $A\star(BC)=(A\star B)(A\star C)$. In particular either factor is a right divisor of a product.

Position 0 wins without a scan. Otherwise $s\ge2$. A cell has a history $K=NL$, initially $L$. Its entry is $a=K\star J=K+1$. A read at cut $i$ left-composes the history of every cell at or to the right of $i$. Both allowed reads are of the form $r=a\star Y$.

* KScan takes $Y=J$, giving $r=a+1$ modulo $2^s$.
* OLS takes $Y=K-1=a-2$.

The first moved position of either read is $a(0)=K(1)\ge2$. Thus all the accumulated factors in $N$ fix positions 0 and 1. The [predecessor lemma](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md#3-moving-a-predecessor-across-a-product) gives $N(L-1)\mid NL-1$. Consequently **both** choices satisfy $Y\mid K-1$.

## Matching a single read

Call the mixed scan the source and the all-OLS scan the target. Maintain $\widehat K_i=M_i K_i$ for the histories at each cut, with $M_j=D_{j,i}M_i$ for $j\ge i$. The corrections consist of an ordered sequence of left factors inserted at the cuts. They and their interval products $D_{j,i}$ fix 0 and 1. They start as identities. Include a final cut that only receives updates.

At cut $i$ write $K=K_i$ and $M=M_i$. The same predecessor lemma gives

$$
 M\star Y\ \mid\ MY\ \mid\ M(K-1)\ \mid\ MK-1.
$$

Here the expressions containing parentheses next to $M$ on the right denote composition with the predecessor row. The entry relation follows from the history identity
$\widehat a=(MK)\star J=M\star(K\star J)=M\star a$.
Applying $\widehat a$ to the divisibility above gives

$$
 \widehat r=\widehat a\star(\widehat K-1)=F(M\star r)
$$

for a factor $F$ fixing 0 and 1. Indeed $F$ is the application of $\widehat a$ to the extra factor and $\widehat a(0)\ge2$. For $j\ge i$ set

$$
 M'_j=(\widehat r\star D_{j,i})F M_i .
$$

Then $\widehat r M_j=M'_j r$. The operation applies $\widehat r$ to the old factors to the right and inserts $F$ at the current cut. Thus all interval products remain compatible. Copying the updated last cell duplicates its history and the same correction.

## Dividing at the end of a round

Let $\xi,\zeta$ be the source and target positions. At the receiving cut let $M,M'$ be the corrections before and after the scan, and $P,Q$ the respective source and target scan products. Initially $\zeta=M(\xi)$. Inductively, if $\zeta\ge M(\xi)$, the single-read identity gives

$$
 Q(\zeta)\ge M'(P(\xi))\ge P(\xi).
$$

On a winning target trajectory the left side stays below $s$. So the source cannot saturate. While it still needs to scan, $P(\xi)\ge1$. Strict increase before saturation gives

$$
 Q(\zeta)-1\ \ge\ M'(P(\xi))-1\ \ge\ M'(P(\xi)-1).
$$

This restores the invariant after division. Once the target reaches position zero, the source must already have won or win in the same round.

As in [OLS §2](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md#2-a-table-always-finishes), each read raises the height of its own cell until saturation. Copies inherit the new height. After at most $s$ scans all remaining reads are identities, followed by at most $s$ divisions. Thus each finite trial exits, including failed trials before the first successful one.

This argument concerns power-of-two tables and a common schedule. It does not identify the 107-state physical controller at every width with the 112-state one, which also has a different copy rule. See [the order comparison](Orders.md) for the effect of keeping a permanent last cell.
