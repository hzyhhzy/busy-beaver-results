# An 82-byte JavaScript program for a BMS bound · [中文版](README.zh-CN.md)

[Repository home](../README.md) · [Bounded checker](check.cjs) · [Related 64- and 65-state machines](../bb64-65/README.md)

These programs are scored by JavaScript source bytes. The bounds apply to the integers they return. **Run only the checker below. The large programs have no resource limits.**

~~~js
for(a={},n=i=d=j=18n;i;)j--?a[++i]=(x=a[i-d]??=j<9&&d)>d-j+8n?x+d:x:j=d=a[i--],++n
~~~

We use the ordinary short BM4 fundamental sequences. Write $B_k=(0^k)(1^k)$ and $F_{\lim(\mathrm{BMS})}(x)=F_{B_{x+1}}(x)$. The proof uses the well-foundedness of ordinary BMS, its parent formula and the fixed-index counting lemmas.

| No-input script | Bytes | Height $h$ | Return value exceeds |
|---|---:|---:|---|
| [Full copy](bms-7.golf.js) | 82 | 10 | $F_{\lim(\mathrm{BMS})}(7)$ |
| [Full copy](bms-47.golf.js) | 84 | 50 | $F_{\lim(\mathrm{BMS})}(47)$ |
| [Full copy](bms-97.golf.js) | 85 | 100 | $F_{\lim(\mathrm{BMS})}(97)$ |
| [Full copy](bms-100.golf.js) | 87 | 103 | $F_{\lim(\mathrm{BMS})}(100)$ |
| [Short copy](short-7.golf.js) | 85 | 10 | $F_{\lim(\mathrm{BMS})}(7)$ |

Evaluate the source as a non-strict JavaScript script in a fresh environment. All five files are ASCII with no final newline. The last iteration of the `for` loop evaluates a comma expression ending in `++n`. That BigInt is the script's completion value. There is no standard output. We assume sufficient time, object storage and BigInt capacity for any finite computation. All unbounded indices and counts use BigInt.

## 1. Copying a block of integers

The following Python loop illustrates the dense representation. The seed is $h$ zeros followed by $h$ copies of $h$. After popping a positive $d$, take the last $d$ slots. Let $r$ be the length of their final run of nonzero slots. For a value $v$ at zero-based offset $t$ in this block, add $d$ to the copy precisely when $v>t+r$.

~~~python
a = [0] * h + [h] * h
while a:
    d = a.pop()
    if d:
        b = a[-d:]
        r = b[::-1].index(0)
        a.extend(v + d * (v > i) for i, v in enumerate(b, r))
~~~

The JavaScript full-copy programs pad each column to $K=2h-2$ slots. The extra slots stay empty. In column $u$, a slot pointing to parent column $P$ stores $K(u-P)$. The padded test is $v\ge t+h$. The dense and padded rules give the same parent columns before and after each positive cut. The JavaScript count includes individual writes.

Suppose the top occupied row $r$ of the final column $J$ points to column $c$. Then $d=K(J-c)$. The copy starts at $(c,r)$ and ends just before $(J,r)$. A source at $(u,s)$ has offset $t=K(u-c)+s-r$, so

$$
v\ge t+h\quad\Longleftrightarrow\quad KP+s\le Kc+r-h.
$$

On the first cut $c=0$ and no positive distance passes the test. Row $h-1$ is then empty and remains empty. On every subsequent cut, any positive source satisfies $s\le h-2$. If $P<c$, then $KP+s\le Kc-K+h-2=Kc-h$, which passes the test. If $P\ge c$, the test fails. Thus edges to earlier columns keep their old targets by gaining $d$ in distance. All other edges move with the block.

For the dense layout with column width $h$, the same calculation gives $v>t+r$ exactly when $hP+s<hc$, or $P<c$. Occupied rows form an initial segment of each column. The preceding column ends in an empty slot, including on the first cut when it is the root. The block contains at least one column's worth of slots, so counting backward to the first zero recovers $r$.

## 2. One loop for both pops and writes

Number columns and rows from zero. Put the bottom of column 1 at address $C=K-h+2=h$. The empty root occupies addresses $C-K$ through $C-1$. The last seed slot has address $C+h-1=K+1$ and value $K$. Start immediately after popping it. The last address $i$, span $d$ and remaining write count $j$ now all equal $K$. Initialize the counter $n$ to $K$ as well.

* If the old value of `j--` is nonzero, write one copy. Evaluating `a[++i]` before `a[i-d]` reads exactly the corresponding old slot. During this read $j=d-1-t$, so `x>d-j+8n` tests $x\ge t+10$. For height $h$, replace 8 by $h-2$.
* Otherwise `j=d=a[i--]` pops the next slot. An empty slot stores `false`, whose post-decrement test uses the exact small integer zero. Only a positive BigInt enters the write branch. Each pop or write increments $n$ once.
* The assignment `??=` initializes a missing address on its first read. The first copy reads addresses $1,\ldots,K$ while $j$ runs from $K-1$ to 0. Only the final $h-1$ addresses hold the remaining seed edges. The expression `j<9&&d` assigns them $K$ and assigns the others `false`. In general the cutoff is $h-1$. All live positive addresses now have values. Any later missing source must be in the root, in a row $s\le h-2$. The cut column must be the root and $t=s-r\le h-2$. Thus $j=d-1-t\ge K-h+1=h-1$, so the same expression correctly produces an empty slot.

## 3. Termination and the count

By the [ordinary BM4 parent formula](../bb68/lemmas/canonical-covers.zh-CN.md), a positive cut gives the whole of $M[1]$ followed by the lowest $r$ rows of the second seam in $M[2]$. To obtain this projection from $M[2]$, delete later columns and clear any excess high rows in the last column. Each clearing step takes ordinary $[1]$ and truncates back to the same width. The fixed-length vector of parent-chain depths in the last column decreases lexicographically, lowest row first, while preserving the rows we need. Thus a positive cut is a strict BMS descent. Popping an empty slot preserves the projection or deletes an empty column. An infinite run would require infinitely many positive cuts, contradicting BMS well-foundedness.

**A uniform choice of columns.** The first $h$ positive cuts use rows $h-1,\ldots,0$, each spanning one column. After cut $t$ there are $h-t$ trailing low slots, all pointing to column $t$. The parent of row $s$ in column $u$, for $1\le u\le t$ and $0\le s\le h-2$, is

$$
P_s(u)=\min(u-1,h-2-s).
$$

This follows by induction. Each seam retains the low rows of the old last column and inherits the other rows from its left neighbor. Cut $h+1$ goes from row $h-2$ of column $h$ to column 0. Column $h$ retains its lowest $h-2$ rows. For $1\le u\le h-1$, column $h+u$ has parents $h+P_s(u)$. In the prefix ending at column $2h-2$, select

$$
0,\quad h-3,\quad h,\quad h+1,\quad h+2,\ldots,2h-2.
$$

Row 0 of column $h-3$ reaches 0. In column $h$, row 0 reaches $h-3$ through $h-2$ and row 1 points directly to $h-3$. All $h-1$ rows of column $h+1$ point to $h$. The remaining $h-3$ columns point to their immediate predecessors in row 0. The ten-row instance selects `0,7,10,11,12,13,14,15,16,17,18`.

Put $x=h-3$. The required numbers of edges per column are $0,1,2,x+2$ followed by $x$ ones. Each required edge goes to the preceding selected column along a nonempty ancestor chain in the same row. This covers $\Sigma(W(B_{x+1})Z^x)$ with its final column aligned. The [fixed-index comparison](../bb68/lemmas/fixed-index.md) gives at least $e_{F_{\lim(\mathrm{BMS})}(x)}$ empty-column deletions on the ordinary $[1]$ trajectory of this prefix, where $e_0=1$ and $e_{m+1}=2^{e_m}$.

At the level of completed pops and their associated copies, each step preserves the prefix obtained by dropping the last slot and reduces length by at most one. A run continued to the empty word must therefore visit every designated prefix. In particular, the extra slots after $M[1]$ eventually disappear, and each ordinary empty-column deletion costs at least one actual empty pop. The script stops at $i=0$, leaving only empty root addresses $C-K,\ldots,0$. The initial count $K$ covers the omitted $K-C+1$ empty pops. The first precomputed pop was positive. Consequently $n\ge e_{F_{\lim(\mathrm{BMS})}(x)}>F_{\lim(\mathrm{BMS})}(x)$.

## 4. The 85-byte short copy

The [short version](short-7.golf.js) takes $h=10,K=19$ and writes $d-1$ slots per positive cut, as in the [binary machines](../bb64-65/README.md). It uses `--j` with `true` as the empty marker, which decrements to zero. Column 1 starts at address 0. Immediately after the initial pop, $i=n=8$ and $d=j=19$. On the first read of a missing address, `i<d||d` supplies an empty slot at negative addresses and $K$ elsewhere. The first copy skips the original row 8, but the second copy reads it with span $K$. All later new slots are explicitly written.

The threshold proof in Section 1 still applies. At the second seam keep only the lowest $\max(0,r-1)$ rows. When $r=0$, only the final empty slot of $M[1]$ is omitted. The termination argument still holds. Synchronize one empty slot before the end of each column. Each ordinary empty-column deletion now costs at least $K-1$ empty pops.

The first five control rows are $9,7,5,3,1$, each cutting to the adjacent column. Retaining low rows and inheriting higher ones gives parent $\min(u-1,\lfloor(8-s)/2\rfloor)$ in column $1\le u\le5$, row $0\le s\le8$. Cut six runs from row 8 of column 5 to 0, producing columns 6 through 9 and the lowest seven rows of column 10. Cut seven runs from row 6 of column 10 to 6. It keeps parent 9 in row 0 of column 10 and copies columns 7 through 9 to columns 11 through 13. In the prefix ending at column 13 select `0,3,5,6,7,8,9,10,11,12,13`. The two lowest rows of column 5 reach 3, all nine rows of column 6 point to 5, and the bottom row of each following column points to its predecessor. This gives the same cover with $x=7$.

At $i=0$ the script has just popped the positive distance in row 1 of column 1. Continuing would write and then pop $K-1$ empty slots, leaving the root and the bottom of column 1. Processing that last positive slot would leave $2K-1$ empty slots. The early exit thus omits at most $3K-2$ empty pops. With $F=F_{\lim(\mathrm{BMS})}(7)\ge2$, the return value is at least $8+(K-1)e_F-(3K-2)>F$.

## 5. Bounded verification

Run the checker from this directory with Node.js. It independently generates two complete BM4 copies and compares the retained slots with the script. The full-copy programs are also checked against the dense rule at every positive cut. The tests cover the selected column maps, threshold cases at large addresses and a complete two-row example. They limit time, steps and word size.

~~~text
node --single-threaded --v8-pool-size=1 --max-old-space-size=192 check.cjs
~~~

For the 82-byte version the checker compares 75 operations, including 39 positive cuts, over 34,148 loop iterations. The uninstrumented two-row example returns 28. The general proof above establishes termination and the bounds beyond the tested prefixes.
