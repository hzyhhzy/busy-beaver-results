# The numerical lower bound · [中文版](schedules.zh-CN.md)

[Overview and rules](README.md) · [Machine proof](machine.md) · [BLTY finite-table lemmas](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/finite.md)

Assume BLTY is total. This follows from the [I0 upper bound](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/upper.md). For $x\ge1$ write $B_j(x)=\mathrm{BLTY}_j(x)$, $g_j(x)=B_j(x)-2$, and let $D_j(x)$ omit the first split. Put

$$
G_0=g_3,\qquad G_{i+1}(x)=G_i^{[x]}(x),\qquad
N=\left\lfloor\frac{g_5(1)}2\right\rfloor .
$$

We prove $D_{14}(2)>G_9(N)$, then estimate $N$ itself.

## 1. Positions and peaks

All uses of the finite-table lemmas below refer to [this companion proof](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/finite.md), especially §§2–5 and §7. In order $s$ use the position $\nu(y)$, the trailing-zero count, with $\nu(0)=s$. A row sends $p$ to $\nu(a\star 2^p)$. Actions increase strictly up to saturation at $s$ and never lower a position. A scan with combined action $R$ sends a positive input $p$ to $R(p)-1$ unless $R(p)=s$, which loses the trial. Position zero after subtraction wins.

Write $J$ for row 1, $I$ for row 0, $XY$ for composition with $Y$ first, and $X\triangleright Y$ for application. On rows the last two operations are $a\star(b+1)-1$ and $a\star b$. We use

$$
(X\triangleright Y)X=XY,\qquad
(XY)\triangleright Z=X\triangleright(Y\triangleright Z),\qquad
X\triangleright(YZ)=(X\triangleright Y)(X\triangleright Z).
$$

At a cell with history $T$, the row is $a=T\triangleright J$. Its BLTY read acts by $a\triangleright(TJ)$. Section 5 permits a smaller schedule to skip cells or read ordinary squares $a\triangleright a=T\triangleright L$, with $L=J\triangleright J$ (row 2). The history in that schedule uses its own reads. At each positive checkpoint of the smaller schedule, the full computation is still active and has at least that position, provided its trial succeeds. This follows from the ordered corrections in §5. In particular the comparison applies to an entire sequence of choices, even if the choices change between scans.

We evaluate finite prefixes in a common sufficiently large table. To justify this convention, totality gives stable unsaturated $L(p)$ on all positive positions by the first BLTY read. As $LJ=J^2$ and $J(0)=1$, the orbit $c_i=J^i(0)$ exists at all finite indices and increases strictly. This bounds $J(p)$ for every fixed $p$ by monotonicity. Stability extends to arbitrary finite words by induction. For $X\triangleright Y$ choose $t$ with $X(t)\ge p$, and use $(X\triangleright Y)(p)\le X(Y(t))$. Projection then fixes every unsaturated value. This is the argument of §7 extended to finite terms.

The least successful order is one more than the largest **pre-subtraction** position on a successful run. Indeed the reads are independent of the position, and projection preserves every earlier unsaturated action. A trial at any smaller allowed order at or below the peak loses at the first value reaching that order. The peak is at least the input, so the lower restriction $s>x$ is respected. Thus $g_j(x)$ is the largest **post-subtraction** position. We can interrupt a computation at that peak to start another. Each $g_j$ is increasing since the same finite prefix from a higher input preserves at least the original difference.

Omitting the first split gives

$$
D_j(x)\le B_j(x),\qquad D_j(x+1)\ge B_j(x).
$$

For the first comparison skip the left child of the first split and all its descendants, or do nothing if $j=0$. For the second skip the entire first unsplit scan, spending one position. All subsequent active cells then have fresh initial histories.

## 2. Two square reads

We have $c_1=1,c_2=2,c_3=4$ by small tables, and $L(c_i)=c_{i+1}$ for $i\ge1$. As $L$ fixes 0, the action $L^{i-1}\triangleright J$ sends 0 to $c_i$ and $c_i$ to $c_{i+1}$. Strict increase gives $c_{i+1}\ge2c_i$ for $i\ge1$. In particular, if $c_i\le x<c_{i+1}$ with $i\ge1$, then

$$
L^2(x)\ge c_{i+2}\ge 2c_{i+1}>2x.
$$

A square read at history $T$ changes that history to $(T\triangleright L)T=TL$. Write $V_t=L^t\triangleright L$. It sends $c_i$ to $c_{i+1}$ for $i\ge t+1$ by $V_tL^t=L^{t+1}$. When the two leftmost cells have just split from history $L^t$, two square reads act by $V_t$ and $V_t\triangleright V_t$ in order, for a combined action $V_t^2$. With $t=0$ this yields

$$
g_j(x)\ge L^2(x)-1\ge2x\qquad(j\ge1,\ x\ge1).
$$

## 3. Using reserved cells

An unused mark-$m$ cell can wait any number of rounds if nothing to its left is read. At each split follow the **right** child, which keeps the mark and history. Once ready, use only that cell and its descendants, starting with the next split. Earlier unused cells are simply skipped. This permits a succession of disjoint computations **from right to left**.

Start $B_{m+1}(k+u)$ with $k$ wholly skipped scans. On each split the rightmost mark-$(m+1)$ cell produces a new mark-$m$ cell on its left. Reserve these $k$ cells as above. The position is now $u$. In reverse order of birth use each reserved cell until the peak for the current input is reached. Comparing the complete schedule to the full run gives

$$
g_{m+1}(k+u)\ge g_m^{[k]}(u)
\qquad(m,k,u\ge1).
\tag{1}
$$

A second comparison uses a nonempty common history $S$. Suppose a reserved cell has history $S$ when activated, with main position at least $S(x)$. Within its descendants, use ordinary BLTY reads. To compare with a fresh computation at input $x$, use the correction induction of §5 with the empty cut correction fixed at $S$. Initially all corrections are $S$. During a scan, when the actual read history is $XT$ and the fresh one is $T$, the read acts by

$$
(X\triangleright a)\triangleright(XTJ),\qquad a=T\triangleright J.
$$

Since $XTJ=(X\triangleright(TJ))X$ and both factors right-divide their product, this action has $X\triangleright(a\triangleright(TJ))$ as a right factor. The induction only uses that successive corrections are left multiples of the previous ones, and its initial prefix equation is $IS=SI$. It therefore gives $\widehat R M=M'R$ for each scan and every end correction remains a left multiple of $S$. Strict increase before saturation propagates the position inequality through subtraction. Thus the new post-subtraction position is at least $S$ of the fresh one at every checkpoint.

In $B_m(1)$, $m\ge3$, use the leftmost pair of squares in each of the first two rounds, skipping everything else. Number rounds from 0 and let $y_t$ be the position after $t$ rounds. Then $y_1=c_3-1=3>c_2$ and $y_2\ge c_4=L^3(1)$ by strict increase. The two leftmost marks are $m-2,m-1$ and their histories $L^2,L^3$. Activate the second cell first. Its descendants can reach at least $L^3(g_{m-1}(1))$. The first cell still has history $L^2$, and can use the fresh benchmark $L(g_{m-1}(1))$. We obtain

$$
g_m(1)\ge L^2\bigl(g_{m-2}(L(g_{m-1}(1)))\bigr)
\ge4g_{m-1}(1).
\tag{2}
$$

## 4. Nine levels

Set $a_j=2j+2$. We claim that for $j\ge1$ and $x\ge2$,

$$
g_{j+3}(a_j x)\ge a_j G_j(x).
\tag{3}
$$

For $j=1$ use (1) with $k=u=2x$. The first $x$ iterations reach at least $G_1(x)$. The rest multiply by at least $2^x\ge4$. For the induction step use $k=2x$, $u=a_j x$. Applying (3) successively, the first $x$ iterations of $g_{j+3}$ reach at least $a_j G_{j+1}(x)$. Even one further doubling suffices for $a_{j+1}$.

We have $N\ge2$ by (2), and $g_{13}(1)\ge4^8 g_5(1)\ge20N$. Apply (2) at $m=14$, then (3) at $j=9$ and $x=N$.

$$
D_{14}(2)\ge B_{14}(1)
\ge2+L^2\bigl(g_{12}(20N)\bigr)
\ge2+L^2\bigl(20G_9(N)\bigr)>G_9(N).
$$

## 5. Size of the starting argument

Let $q(k)$ be the first order with first-row period $2^k$, and $Q(t)=q^{[t]}(5)$. Section 2 of the companion proof gives $q(c_i+1)=c_{i+1}+1$. Hence $Q(t)=c_{t+3}+1$. Put $A=Q(4)$. We show $N\ge Q^{[A]}(A)$ using only square reads in $B_5(1)$.

Read the first two cells in each round and skip the rest. The first five rounds use $V_t^2$ for $0\le t<5$. From $y_2\ge c_4$ we get $y_3\ge c_6-1\ge c_5$, then $y_4\ge c_7-1\ge c_6$ and $y_5\ge c_8-1$. The first two histories are now $L^5,L^6$, with marks 0 and 1. At the next split take the left child of the second cell. The first two cells thereafter both have mark 0. If their histories have exponents $r\le s$, a square at the first advances both exponents by one since $V_rL^s=L^{s+1}$. A square at the second advances just the second again. Thus round $5+i$ acts first by $V_{5+i}$, then by $V_{7+2i}$, sending $c_{7+2i}$ to $c_{9+2i}$ before subtraction.

Put $a=A-2=c_7-1$. Since $y_5\ge c_7+a$, strict increase gives

$$
y_{5+i}\ge c_{7+2i}+a-i\qquad(0\le i\le a).
$$

Now use only the first cell. At $t=5+a$ its history is $L^t$, the current position is at least $c_M$ with $M=7+2a$, and $M-(t+1)=A-1$.

While $M-(t+1)>0$, use the lower benchmark $c_{M-1}$ with excess at least $b=c_{M-1}$ by doubling. For $0\le j<b$, $V_{t+j}$ sends $c_{M-1+j}$ to $c_{M+j}$. The subtraction costs at most one unit of excess each time. This gives

$$
t'=t+b,\qquad M'=M-1+b,\qquad y_{t'}\ge c_{M'}.
$$

The difference $M-(t+1)$ drops by exactly one. In terms of $z=M-4$, each of the $A-1$ repetitions gives $z'=z+Q(z)-2\ge Q(z)$. The initial $z=2A-1$ is strictly larger than $A$. By strict increase of $Q$, at the last checkpoint

$$
N\ge\lfloor c_M/2\rfloor\ge c_{M-1}=Q(z)-1\ge Q^{[A]}(A).
$$
