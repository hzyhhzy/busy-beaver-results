# Reading and checking the machines

[Candidates](README.md) · [Bounded reference code](scans.py) · [Run all finite checks](verify.py)

The tables use a two-way infinite binary tape, initially all zeros. Start in state 0. A row gives its number and the two actions on 0 and 1, in that order. For example, `1L17` writes 1, moves one cell left and enters state 17. Each program has exactly one halting entry, `1RH` on a zero. The last transition is counted, and H is not a working state.

| Machine | Numbered table | Source | Rewrites | State map | Checker |
| --- | --- | --- | --- | --- | --- |
| KScan | [107](kscan107/machine.tm) | [160 labeled states](kscan107/source.txt) | [edits](kscan107/edits.json) | [190 to 107](kscan107/quotient.txt) | [verify](kscan107/verify.py) |
| Spool | [108](spool108/machine.tm) | [166 labeled states](spool108/source.txt) | [edits](spool108/edits.json) | [193 to 108](spool108/quotient.txt) | [verify](spool108/verify.py) |
| Sentinel | [112](sentinel112/machine.tm) | [174 labeled states](sentinel112/source.txt) | [edits](sentinel112/edits.json) | [207 to 112](sentinel112/quotient.txt) | [verify](sentinel112/verify.py) |

## One scan at a power-of-two width

In the ordinary order-$s$ Laver table use residues modulo $m=2^s$. Row 0 is the identity. For $a\ne0$ put $a\star0=0$ and

$$
a\star(b+1)=(a\star b)\star((a+1)\bmod m).
$$

The cell list starts at $(3,3)$. The main number starts at $2^p$ when the starting position is $p$. Each scan has three steps.

1. Read cells from left to right. At the **current** value $a$, take $r=a+1$ for KScan and $r=a\star(a-2)$ for Spool or Sentinel. Replace every cell $u$ from this cell onward, and also the main number, by $r\star u$.
2. KScan and Spool append the updated last cell. Sentinel inserts a copy of the updated penultimate cell just before the last cell. Thus a scan ending in $(a,b,c)$ produces $(a,b,c,c)$ or $(a,b,b,c)$ respectively.
3. Divide the main number by two. Zero rejects the trial and an odd number wins. Otherwise scan again.

Only the trailing-zero count of the main number matters to the position calculation. A nonzero even number at position $p$ passes through row $r$ to position $f_r(p)$, then the single division removes one unit at the end of the scan. Reaching the saturation value $s$ before division rejects the trial. See the [ordinary OLS rule](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/ols.md).

## The blank tape supplies the input

The three machines try physical widths $W=8,12,16,\ldots$. At a dyadic width the initial computation uses $6\star(-4)$ modulo $W$. A zero retries. A nonzero value gives the starting position

$$
p=\nu_2\bigl(6\star(-4)\bigr)-1.
$$

The number 3 in the [fixed-input argument](notes/Sentinel.md) is a lower comparison position. The physical input is supplied by the pilot. Treating the numbered programs as externally supplied with an arbitrary OLS input would change the problem.

The arithmetic uses reversed unary lengths. Put $V=2^{\lceil\log_2 W\rceil}$, $P=V-W$ and

$$
 Z(u,v)=-\bigl((-u)\star(-v)\bigr)\bmod V.
$$

The pilot computes $Z(W-6,4)$. A non-dyadic width cannot simply be treated as a Laver table of size $W$. For Sentinel the [small reference](sentinel112/reference.py) begins with $P+1,P+3$, applies the prefix $P$, and adds two when the first working operand has residue 1 modulo 4. At $P=0$ this recovers $3,3$. The [controller argument](notes/Widths.md) explains the projection at intermediate widths for Sentinel. The two smaller programs have their own finite checks.

## What the certificates verify

The symbolic source admits unspecified actions on branches that the construction does not use. The checker starts with a zero tape window, adds both possible new boundary bits whenever the head moves, and computes a finite overestimate of reachable windows. This proves three omitted transitions unreachable already with seven cells on either side. It also checks finite examples of arithmetic, cell reads and scan endings.

The edit log records local changes and context refinements. On the relevant windows the old and new paths must meet at a common local configuration before leaving the window. Context specializations can increase the number of partial states. The final map identifies compatible states and checks each specified successor against the numbered machine. The finite examples alone cannot prove termination or a uniform simulation at all widths.

| Blank-tape observation | KScan | Spool | Sentinel |
| --- | ---: | ---: | ---: |
| Halt state entered from state | 88 | 93 | 106 |
| Width 8 checkpoint | 475 | 475 | 475 |
| Width 12 checkpoint | 1374 | 1378 | 1378 |
| Width 16 checkpoint | 7305 | 7175 | 7405 |
| Bound on old time divided by new time in the edit log | $729/2$ | $2187/4$ | $2187/4$ |

The checkpoint numbers count executed steps from the blank tape. None is a halting time.
