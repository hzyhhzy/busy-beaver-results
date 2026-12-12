# A 68-state machine exceeding the BMS diagonal · [中文版](README.zh-CN.md)

$$
BB(68)\ \ge\ \mathrm{time}(M)\ >\ F_{\lim(\mathrm{BMS})}(6)=F_{B_7}(6).
$$

The machine starts in state 0 on an all-zero, two-way infinite binary tape. Each transition writes one bit and moves one cell. $BB(s)$ counts the greatest halting time over machines with $s$ working states and a separate halt exit. For the ordinary short BM4 fundamental sequences, put $B_r=(0^r)(1^r)$ and $\Lambda=\lim(\mathrm{BMS})$, with $F_\Lambda(x)=F_{B_{x+1}}(x)$. We use $F_0(x)=x+1$, successor iteration $x+1$ times, and $F_\lambda(x)=F_{\lambda[x]}(x)$ at limits. [Binary transition table](BMS-68-x6.tm)

## BMS bounds by state count

The [64- and 65-state construction and proof](../bb64-65/README.md) covers the first three transition tables.

Each row gives $BB(s)>F_\Lambda(x)$. The middle column is the largest input certified by a machine in this collection using at most $s$ states. Each link in the last column opens a complete table with exactly $s$ states, labelled by the input that table certifies. A dash marks an input inherited by adding unreachable states, which preserves the running time. For example, the 71-state machine gives the input 15 at 72 states as well.

| Working states $s$ | Input $x$ | Transition tables at exactly $s$ states, by input |
| ---: | ---: | --- |
| 64 | $6$ | [4](../bb64-65/BMS-64-x4.tm) · [6](../bb64-65/BMS-64-x6.tm) |
| 65 | $7$ | [7](../bb64-65/BMS-65-x7.tm) |
| 66 | $7$ | [7](../bb66/BMS-66-x7.tm) |
| 67 | $7$ | — |
| 68 | $7$ | [6](BMS-68-x6.tm) |
| 69 | $12$ | [5](variants/BMS-69-x5.tm) · [6](BMS-69-x6-basis-edge.tm) · [7](variants/BMS-69-x7.tm) · [9](variants/BMS-69-x9.tm) · [12](variants/BMS-69-x12.tm) |
| 70 | $14$ | [5](variants/BMS-70-x5.tm) · [9](variants/BMS-70-x9.tm) · [10](variants/BMS-70-x10.tm) · [12](variants/BMS-70-x12.tm) · [13](variants/BMS-70-x13.tm) · [14](variants/BMS-70-x14.tm) |
| 71 | $15$ | [14](variants/BMS-71-x14.tm) · [15](variants/BMS-71-x15.tm) |
| 72 | $15$ | [13](variants/BMS-72-x13.tm) |
| 73 | $15$ | [7](variants/BMS-73-x7.tm) · [15](variants/BMS-73-x15.tm) |
| 74 | $15$ | [11](variants/BMS-74-x11.tm) · [15](variants/BMS-74-x15.tm) |
| 75 | $15$ | [14](variants/BMS-75-x14.tm) |
| 76 | $21$ | [5](variants/BMS-76-x5.tm) · [21](variants/BMS-76-x21.tm) |
| 77 | $23$ | [5](variants/BMS-77-x5.tm) · [23](variants/BMS-77-x23.tm) |
| 78 | $23$ | [9](variants/BMS-78-x9.tm) |
| 79 | $230$ | [14](variants/BMS-79-x14.tm) · [230](variants/BMS-79-x230.tm) |
| 80 | $230$ | — |
| 81 | $3100$ | [254](variants/BMS-81-x254.tm) · [3100](variants/BMS-81-x3100.tm) |
| 82 | $3100$ | — |
| 83 | $46000$ | [46000](variants/BMS-83-x46000.tm) |
| 84 | $46000$ | [254](variants/BMS-84-x254.tm) · [46000](variants/BMS-84-x46000.tm) |
| 85 | $10^{15}$ | [1e15](variants/BMS-85-x1e15.tm) |
| 86 | $10^{15}$ | — |
| 87 | $10^{600}$ | [1e600](variants/BMS-87-x1e600.tm) |

The 69-state table for $x=12$ and the 70-state table for $x=14$ reach an ancestor cover of $\Sigma(W(B_{x+1})Z^x)$ after 10 and 11 positive cuts, respectively. Their certificates give every column of the cover and the bit flips used to merge states. Some earlier tables also copy $v_0$. For a cut above row zero this retains one more low row of the second seam. At row zero it retains an empty separator slot. The same truncation and prefix argument applies. The 76-state table for input 5 uses a local simulation costing at most two old steps per new step. The forest bound $e_{F_{B_6}(5)}$ absorbs this factor. [Machine parameters and witnesses](variants/certificates.json)

For the larger inputs, let $H$ be the seed height and $\Delta_{k,m}$ the $m$-column diagonal of height $k$. After one short cut the target covers $\Delta_{H-2,3}$. Trading a row for width replaces $(k,m)$ by $(k-1,2m-2)$ while preserving the lower bound on fixed-index deletions. Taking $t=\lceil\log_2(x+2)\rceil$ gives width $2+2^t\ge x+4$. If $H-2-t\ge x+2$, the diagonal covers the required forest. The 85- and 87-state printers take $(v,j)=(3,3)$ and $(4,5)$. The first pass supplies exponent $n=v^j+j+3$ to the second. The second writes $v^n+n+1$ ones and four counter units are spent in startup, giving seed height $H=v^n+n-3$. For 87 states this is $4^{1032}+1029$. At $x=10^{600}$, 1,994 row trades suffice. [Row-for-width proof (Chinese)](lemmas/counting.zh-CN.md)

From this directory, run `python -B variants/verify.py` to check the 32 additional tables. It checks the named transitions, the finite column maps or row-trade inequalities, and the state encodings where used. The two tables for input 6 are covered by `python -B verify.py`. [Family verifier](variants/verify.py)

## The tape rule

Number the slots in column $j$ by $Kj+r$, with $K=18$ and rows numbered from zero. Only the lowest $H=9$ slots can have parents. A slot in column $j$ with parent in column $p$ stores the span $d=K(j-p)$. Its tape field consists of $d+5$ ones. An empty slot uses three ones. The fields run from newest to oldest and are separated by single zeros. The oldest empty slots of the original root are supplied as needed.

An empty leading slot is deleted. If the leading slot has span $d$, remove it and call the widths of the retained tail $v_0,v_1,\ldots$. Supply empty slots until the tail has at least $d+1$ fields. Before that tail, insert the following $d-1$ fields in increasing order of $i$:

$$
v_i+d\,\mathbf{1}_{v_i\ge 15+d-1-i},\qquad 1\le i<d.
$$

The threshold implements a BMS parent test. Write $Kj+r$ for the active slot, $Kp+r$ for its parent, and $KP+s$ for the parent of the source field at slot $Kj+r-1-i$. Substitution reduces the test to $KP+s\le Kp+r-10$. Since $0\le r,s<9$ and $9\le10\le18-9+1$, this holds exactly when $P<p$. A copied pointer crossing the cut keeps its old parent. A pointer whose parent lies inside the copied block moves with that block. An empty slot always stays empty.

## Why it halts

Read the slots as ordinary BM4 parent columns. For a positive cut in row $r$, the copy rule preserves the whole ordinary $M[1]$ in this projection. It also keeps the bottom $\max(0,r-1)$ rows of the next seam column of $M[2]$ when there are any. For $r=0$ the omitted slot is an empty separator slot at the top of the last column. The matrix it represents is unchanged.

This projection is a strict BM4 descendant. Start at $M[2]$ and truncate to the required seam using $[0]$. To remove excess high parents in the last column, take $[1]$ and truncate back to the old width. Lower rows stay fixed and the control parent is replaced by its own parent or disappears. The finite tuple of parent indices in the last column, read from the lowest row upward with an absent parent valued at $-1$, strictly decreases. Stop as soon as the desired lower rows remain. Entirely empty columns are ordinary successor deletions. The standard seed is $B_9$ and only finitely many empty slots can be removed between cuts. BM4 well-ordering therefore gives halting. [Parent formulas and truncation lemma (Chinese)](lemmas/canonical-covers.zh-CN.md) · [Hunter's well-ordering theorem](https://arxiv.org/abs/2307.04606)

Every slot step keeps the prefix preceding the removed slot in chronological order, and the right endpoint can recede by at most one slot. Thus the terminating run visits the $M[1]$ prefix after each cut, including cuts that initially leave extra seam rows. Applying this observation successively accounts for every ordinary fixed-$[1]$ successor deletion. The unmaterialized part of the initial root can save at most the last empty-column deletion. The startup takes more than one step.

## What the finite witness proves

Let $Z$ be a zero column. Form $W(A)$ by prepending $Z$ and adding one to the bottom coordinate of each old column. Form $\Sigma(A)$ by prepending a zero column and putting a consecutive parent chain below the old rows. The fixed-index forest lemma gives two comparisons. The first translates $F$ into Hardy evaluation, and the second stores the changing Hardy argument in the chain. Writing $s_C(1)$ for the number of zero-column deletions at fixed index 1, these comparisons give

$$
H_{W(A)}(x)=F_A(x),\qquad
s_{\Sigma(W(A)Z^x)}(1)\ge e_{F_A(x)},\qquad e_0=1,\quad e_{k+1}=2^{e_k}.
$$

For $A=B_7$ and $x=6$ this exceeds $F_{B_7}(6)+1$. The lower bound passes from a source to a terminating target if an increasing map of columns matches their final columns and sends every source parent edge to a nonempty ancestor chain in the same target row. [Comparison and its three constituent lemmas](lemmas/fixed-index.md)

The source $P=\Sigma(W(B_7)Z^6)$ has ten columns. Its first four parent lists are empty, $(0)$, $(1,1)$ and eight copies of $2$ in a single column. Each of the remaining six columns has just its predecessor as bottom-row parent. The seven positive cuts from the blank-tape seed, interspersed with nine empty-slot deletions, give a target with 15 columns. The column map, numbered from zero, is

$$
(2,3,5,6,7,8,10,11,12,14).
$$

The final image is 14. Both checkers verify every parent edge, including all eight rows at source column 3. One reconstructs the seven projected cuts. The other decodes the actual binary tape after 15,276,275 moves. The prefix argument then applies to the rest of the run. This proves the strict Busy Beaver bound. [Certificate](certificate.json) · [Projected cuts](verify.py) · [Replay of the binary table](replay.cjs)

## How the transition table implements the rule

* **Startup.** A unary printer with $u$ input units writes $4u-1$ ones, using one fewer write on its first pass. The entry counts for the seed counter, comparison threshold and field width are 3, 4 and 6 respectively. The raw counter is 11 and cleanup leaves $11-2=9$ seed fields. The field width is 23, giving stride $23-5=18$. Moving the boundary supplies one unit to the comparison printer, giving $S=16$. Its divider offset is $+1$, so the initial threshold is $S+1-2=15$. On the final table the nine seed fields of width 23 are present after exactly 4,255 moves.
* **Copy.** Mark the source cursor and supply empty fields at the root as it advances. Split the last two bits of $v_0$ with a zero so the isolated final one marks where copying must stop. Sweep the selected fields from oldest to newest. A movable divider between two unary fields counts the copied source bits down to the current threshold. On first reaching it, refill from the preserved span register as a nested use of the same copy routine, appending exactly $d$ extra bits. After saturation further source bits are copied once. Completing a field restores the divider and raises the threshold by one for the next field. Restoring the marker recovers $v_0$ in the retained tail.
* **Cleanup.** At the end of the $d-1$ copied fields the three working lengths are $1,d+15,d+2$. All true spans are multiples of 18, so these lengths have parity odd, odd, even. The eraser passes odd fields and finishes with the even field. Moving the divider during seed printing likewise gives its temporary newest field even width 24, so the same eraser removes that field. The scan and refill loops consume finite unary fields or advance toward the unique marker. [Named kernel](kernel.txt)
* **State merging.** The named binary transitions first map to a 69-state table. For each symbolic control state $q$, flip the tape bits at the head-relative positions $E_q$ given in the certificate. Only four sets are nonempty. For every defined transition moving by $d=\pm1$ to $q'$, the checker verifies $E_q\mathbin{\triangle}(d+E_{q'})\subseteq\{0\}$. Thus the two encodings already agree off the writable cell. The read and written bits at that cell are checked explicitly. The start and halt masks are empty, so induction gives the same blank-tape computation time after merging into 68 states. [69-state basis](BMS-69-x6-basis-edge.tm) · [Masks and table digests](certificate.json)

## Reproduce the checks

Run these commands from this directory with Python 3 and Node.js. Both use only standard libraries.

~~~sh
python -B verify.py
node replay.cjs
~~~

The Python checker verifies both table digests, all 157 defined named transitions in each image, the recoding identity, sample field operations and the ancestor cover. The Node.js replay checks the complete tape after each operation through the finite witness. Halting and the comparison after that point use the mathematical arguments above.
