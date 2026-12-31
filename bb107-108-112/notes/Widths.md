# From a physical width to a power-of-two table

[Notes](README.md) · [Controller](../sentinel112/reference.py) · [Scan rules](../machines.md)

The 112-state machine increments its physical width by four. For a successful trial at **any** such width $W$, put $k=\nu_2(W)$. The controller proves

$$
  \operatorname{Trial}(W)\ \Longrightarrow\ \operatorname{Win}_k((3,3),3).
$$

Here the last 3 is a position, so the comparison main value is $2^3$. In particular $2^k\le W$. This implication does not require the outcomes of earlier trials. It suffices even if the physical search first stops at an intermediate width.

## Decoding the first scan

Take a power $V=2^s$ above $W$ and put $P=V-W$. Thus $\nu_2(P)=k$. The [reference program](../sentinel112/reference.py) can use the dyadic ceiling, which gives $P=0$ at a dyadic width. For a uniform proof we can use $s=W$. For $0<u<V$, row $V-u$ has positive outputs strictly above $V-u$ unless it returns zero in residue notation. Hence $0\le Z(u,v)<u$. Reduction to any smaller table of size at least $u$ preserves this length, so we can change ambient table without changing the physical operation.

In reversed lengths the pilot uses

$$
 Y=-\big((P+6)\star(-4)\big)\bmod V.
$$

A zero retries. Otherwise the initial position is $\nu_2(Y)-1$. Each working scan has an extra prefix $P$ applied to the cells and to the main value. The provisional first operands are $P+1,P+3$. The first, after receiving the prefix, is 1 modulo 4. Erasing two leading ones in reversed notation adds two to the operand. Thus the corrected first cell is

$$
 a_0=P\star(P+1)+2.
$$

This brings it to 3 modulo 4. Subsequent cells stay in that class, since every read is divisible by four. At order $k$, the prefix becomes the identity and the first scan projects to the one beginning with cells $3,3$.

## Why division does not introduce a spurious win

Reduction modulo $2^k$ commutes with table operations, but division by two after the scan could hide saturation. The proof keeps track of positions **before** dividing.

Write $f_A$ for the action of a row on positions. A row of threshold $i$ fixes every position below $i$ and raises every position from $i$ up to saturation. For a regular cell $a$ let $d(a)=\nu_s(a\star(a-2))=\nu_s(a+1)$. Under a received prefix $H$ divisible by four, its threshold becomes $f_H(d(a))$. These are the [ordinary table identities](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md#2-a-table-always-finishes).

**A winning continuation must start below $k$.** At or above $k$ the prefix $P$ raises the position by at least one or saturates. The remaining reads cannot lower it and the final subtraction costs exactly one. It follows that every scan on a winning trajectory ends at most at $k$ before subtraction.

**The first scan ends strictly below $k$.** The pilot valuation is $f_{P+6}(2)$, using the [negative-column identity](#negative-columns). Since $P+6$ has threshold 1, the initial position is at least 2. If $k=2$ the prefix alone would take it above $k$, ruling out a win. Thus $8$ divides $P$. Now $(P+6)\star2=(P+7)\star(P+7)$ has valuation at least 3 since $P+7$ is odd and $8$ divides $P+8$. Strict increase before saturation makes the pilot valuation at least 4. The starting position is therefore at least 3.

The corrected first cell and the unprocessed seed $P+3$ both have threshold 2, by reduction modulo 8. The prefix fixes 2. Just before the second read, the updated first cell and the second cell therefore have the same threshold. The current position is at least this threshold. The second read raises it, leaving the position after division still at least the threshold of the updated first cell.

If the first scan had reached $k$ before division, the second would start at $k-1$ with two copies of that first cell. Each of these two reads must raise the position, since any prefix transports both the position and the comparison threshold. We would reach at least $k+1$ before division, which is impossible.

**Project the later scans.** Compare a scan $Q$ with prefix $P$ to a scan $D$ on the same cells with identity prefix. The [single-read correction](KScan.md#matching-a-single-read), with OLS on both sides, gives $Q=MD$ where $P$ is a right factor of $M$. The correction starts at $P$ and each successive read adds a left factor. Hence

$$
 f_P(f_D(x))\le f_Q(x)\le k.
$$

As $P$ moves $k$, we have $f_D(x)<k$. Both scans have the same reduction modulo $2^k$ because $P$ projects to zero. The reduced position is the minimum of the position and $k$, so the strict inequality also holds for $f_Q(x)$. The decrement is now safe. The written cells project together, including the duplicate made at the end of the scan. Induction gives a winning projected trajectory.

A successful trajectory at a position also wins at every smaller position by monotonicity up to the earlier exit. Thus the projected start may be lowered to position 3. This proves the controller implication. Connecting the numerical tape to this controller is a separate implementation question. The finite checks in this folder cover only the reported cases.

## Negative columns

In residue notation the entries of a row are strictly increasing in positive representatives over one period, ending at the modulus. Projection to a smaller table is compatible with the operation. In particular a power-of-two column and its negative have the same valuation after application of a row. To see this, reduce modulo each $2^j$ in turn. The two columns give zero together, since the period divides one exactly when it divides the other. This proves the pilot identity.

## Small checks

The reference script tests $P=h2^k$ in order $k+3$, for $h=1,3,5,7$. Counting saturation as the order, it gets the following pilot valuations.

| $k$ | $h=1$ | $h=3$ | $h=5$ | $h=7$ |
| --- | ---: | ---: | ---: | ---: |
| 2 | 5 | 5 | 5 | 4 |
| 3 | 6 | 6 | 6 | 6 |
| 4 | 7 | 7 | 7 | 7 |

In every case the prefix applied to the pilot valuation minus one saturates at that order. These tests provide independent examples of the obstruction. The projection proof above covers arbitrary widths.
