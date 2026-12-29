# The unfolded controller · [中文版](machine.zh-CN.md)

[Overview](README.md) · [Integer rules](integer.py) · [Partial transition table](source.txt) · [Verifier](verify.py)

Write $m=D_{14}(2)$ for the least successful order when starting with one mark-14 row, position 2 and no split before the first scan. Let $J,L$ denote the position actions of rows 1 and 2, respectively, as in [the estimates](schedules.md). The binary source and all transformations are given in [the overview](README.md).

## Computation

For positive $p,q$ use any dyadic width $V>\max(p,q)$. Define

$$
 Z(p,q)=-((-p)\star_V(-q))\pmod V,
 \qquad Z(0,q)=q,\quad Z(p,0)=0.
$$

All residues in this note are least nonnegative. For $p>0$ the result lies in $[0,p)$ by the shape of Laver rows. Dyadic projections therefore show that it is independent of $V$. A dyadic $q\ge p$ is divisible by the row period, which is a power of two no greater than $p$. For $p,q>0$ we get

$$
 Z(p,q)=
 \begin{cases}
 0 & q\ge p\ \text{and }q\text{ is a power of two},\\
 Z(Z(p,q+1),p-1)&\text{otherwise}.
 \end{cases}
$$

The second case is the ordinary successor recursion. The inner call advances toward the next qualifying power, and the outer call has strictly smaller first argument. Both inductions are finite. This is a generalization of [the reversed product in the earlier period machine](https://github.com/hzyhhzy/laver-table-results/tree/main/busy-beaver). The extra comparison with $p$ matters for arbitrary operands.

First consider a dyadic trial width $W=8,16,32,\ldots$. The linear search below also tests intermediate widths. A cell of row $a$ and mark $e$ is coded as the two lengths $d+1,\,2e+3$, with $d=W-a$ positive odd. The main operand $X$ is a positive even number with the desired trailing-zero position. In table calculations it represents the residue $-X$. Initially $X=4$. At the beginning of a scan set $H=W$. The prefix action is the composition of all readings in the current scan, in time order, represented by the row $-H\bmod W$. For each old cell, set

$$
 A=Z(H,d),\quad c=Z(A,A),\quad U=Z(A,c+1),\quad
 d'=Z(U,A),\qquad H'=1+Z(U,H-1).
$$

Output $(d',0)$ for a zero mark, otherwise output $(d',e-1),(d',e)$ in that order. Continue with $H'$. Once through the list set $Y=Z(H,X)$. If $Y=0$ retry with the next candidate. If $Y\equiv2\bmod4$ halt. Otherwise set $X=Y/2$ and scan the emitted list.

To verify the formulas, take $W\ge8$. At $H=W$ the reversed product on an operand $b<W$ gives $Z(W,b)=b$, by projection from $2W$ and the bound $Z(W,b)<W$. At every step $A$ is the reversed current odd row, $c$ its reversed square and $-U$ the BLTY action, since the third argument has reversed sign $c+1$. The new aggregate is $(-U)\star_W(1-H)-1$ by the composition law. Every factor has even row, so $H,H'$ are positive even, $A,d'$ odd and $U,c$ even. An odd row has square zero exactly when its period divides an odd column, i.e. the period is one and the row is $W-1$. Thus $c=0$ precisely for $A=1$. Likewise $U=0$ precisely in that case. Each row action on the main operand induces the prescribed action on the trailing-zero position, regardless of the chosen lift or sign. One division occurs per completed scan. The [single-table bound, §4](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/finite.md) allows at most twice the order in scans. It applies to the delayed version too, since each split copies the previous history.

## Tape conventions and control invariants

Use the source names below. At all macro boundaries each integer $a>0$ is a run $1^a$. A comma means one zero unless an explicit gap size is specified. A queue is a nonempty sequence of positive runs with single gaps. Its right end is detected by two consecutive zeros. The left side is working space. A routine looking for a left boundary with two consecutive zeros is called only with that much space between source and queue.

At state PH the head is on the second bit of the leading run $H$, or deeper into that run when reached after the gap-closing sweep. The ordinary queue to be scanned has layout

$$
 H,\ (\text{unread cells}),\ X+1,\ W,\ (\text{already emitted cells}).
$$

Every trial starts with the sole cell $W,31$. Each ordinary cell has even data run and odd tag. A main run $X+1$ is odd. Main versus ordinary is actually recognized by the parity of the *product* after its evaluation. The first state PF1 of the next right operand can also be entered directly from SL3.

### Reversed product

AR starts at an active length $p$ followed by the right-operand length $q+1$. Additional operands $u$ for recursive calls are represented by $u+1$ with single gaps. A gap of at least two after the last operand terminates a call. In the zero case AR sees the separating zero. ZR erases the first bit of the next operand and returns, implementing $Z(0,q)=q$. With no further operand, the second zero invokes ZE. For positive $p$, AP and AK reach the next operand or the end marker EN. The scanner never sees the call $(p,0)$ with $p>0$. A pushed right operand zero can only arise when $p=1$, and the inner result is then zero.

AJ, AW, AS prepare two guard ones and pass the first bit of $q$. After $t$ bits of $q$ have been consumed the sole remaining one among them is in position $2^{1+\lfloor\log_2t\rfloor}-t$. AT, AF, AG, AH move it back by one place or, with AI, place it on the newly arrived bit when it would move past the first. AL therefore sees a final one exactly for a power of two. On a miss, AD and AE refill all but the final place, AC clears the first guard, and DR prepares a duplicate with a one-unit head start.

On a hit CB and CE clear the first guard and retain the second. Compare the $p-1$ source bits other than the first with the $q-1$ holes between the retained guard and the last one. For each matched pair CX erases a source bit at its right edge and CQ fills a hole at the opposite end. CR and CU return. CI tests source exhaustion first. If $p\le q$, CT through CF3 erase the leftover bit, guard and trailing ones and return zero via ZR. Otherwise CA through CV restore the source, erase the last bit of $q$ and enter the same head-start duplicate. Thus both continuing cases have the same ordinary data.

In DO through DS each pass replaces the last bit of the source by a zero and moves the right separator of its middle run left by one, growing a copy on the right. A bit is added on the far left as well. Equivalently the local runs $p,L$ become $p+e,L+1,p$ when the rightmost separator has spare space and $e$ extra units have been seeded on the left. At exhaustion DM consumes the intervening zero. With $L=q$ and $e=1$ the two ones at this junction are exactly the new guards, and the scanner resumes at AS with true right argument $q+1$. The pending operand run has length $p$, encoding $p-1$. This implements the displayed recurrence without a return-address stack.

### The two copies and the inner call

The oH through sH sweeps are a second use of this local copier. On $H,b$ the preparatory sweeps erase the last bit of $b$ to reserve a separator. Copy with $e=0,L=b-1$ to get $H,b,H$. CP0 and CP1 see even length, and PH2 erases the leading bit of the saved $H$. Thus the product is $Z(H,b-1)$, with a double gap before the saved $h=H-1$. The other entry UHP starts from $1^U0^5\,1^A0\,1^H$. It prepares $U+1,A+3,H$ for the same copying procedure. Odd length selects PRU, which erases one leading unit. CPW through CPZ erase the first unit of the right copy and the final two units of the middle run. This gives $1^U0\,1^{A+1}0^4\,1^U0\,1^H$. Its product is $d'=Z(U,A)$ and a four-zero gap preserves the saved $U$ for subsequent use.

The other copier uses a variable spacer. Plant a one at the left of $1^p$, leaving $k$ zeros. At LR, the bit to be copied still exists and the head is on its immediate left neighbor. If it is not the first, LS clears that bit, LT through LV prepend a one to the remote copy, and LW through LZ1 restore the source and move to the preceding bit. The original seed accounts for the first bit. On exit the word is $1^p0^k1^p$. LR1 and its successors inspect the spacer length on return.

For a positive result with a double gap, PR0 restores $H$ by extending $h$ one bit left. An odd result invokes the stack calculation below. An even result means the main operand has been read.

## Saving a call by reassociation

Let $a$ be the current positive row, $a=W-A$, with $A$ odd. Use application $\star$ and composition $uv=u\star(v+1)-1$. Then

$$
 a\star((a\star a)-1)= a\star((a-1)1)
 = (a\star(a-1))(a+1).
$$

The first equality uses $(a-1)1=(a-1)\star2-1=a\star a-1$. The second distributes application over composition. Thus for $A\ge3$ the reversed action satisfies

$$
                U-1=Z(Z(A,A+1),A-2).
$$

There is no wrap in this calculation. The inner reversed value is zero or smaller than $A$, the outer value is less than $W-1$, and $U$ is positive even. Since this is a left-associated product, it uses the **same operand stack** as recursive calls inside $Z$. This removes a dynamic spacer calculation.

Starting from $A,H$ the copier duplicates the leading run three times at spacings six, two and one. At LX1 the tape is

$$
 1^A0\,1^A0^2\,1^A0^6\,1^A0\,1^H .
$$

State `I1` detects a nonblank after the two zeros. At initialization it would find a zero there. It erases this bit and IB and IB2 fill the two zeros. For $A\ge3$ the operands are now $A,A+2,A-1$, so their left product is $U-1$ followed by six zeros and the saved $A,H$. The right operand $A-2$ is odd. Hence the product at this point is positive. E6 reaches UHP. There are two units to append to the result, three to prepend to the saved $A$, and a gap to keep between them. PH now sees $U+1,A+3,H$, exactly the former convention.

When $A=1$, the third operand run has length zero. The first product is $Z(1,2)=0$. The extra separator adjacent to the six blanks is harmless. ZE0 and ZE7 produce the one-bit stand-in and the ordinary mover works for any gap of at least two.

In this last case the saved bits are a one-bit result and a one-bit stand-in for the zero action, separated by at least two zeros. A nonzero action $U$ always has length at least two.

### Move, aggregate and mark

At a four-zero gap, ME starts just beyond the first bit of the suffix queue. The operation takes a source $n$ followed by at least two zeros and that queue. ME through ME3 append a new run of length two. MB, MB2 return until the first double gap to its left. ML consumes one unit at the right of the source. If another remains, MG through MX3 append one bit at the right and repeat. Thus the source disappears and $n+1$ has been appended. MP0 inspects a short directive immediately to its left. With no directive, MM starts the next multiplication.

In this case the source was $d'$, and the remaining front is $U,H,t$ with $t=2e+3$ the old tag. MT distinguishes the one-bit stand-in and erases it if necessary. MT2 and MT3 remove the first two units of the tag. The resulting three-zero gap returns the aggregate product $K=Z(U,H-1)$ to HD2, with residual tag $2e+1$. Here $K$ is positive odd. The head is on the second bit of the residual tag, or on its following zero if $e=0$.

With a one-unit residual tag, RN1 through AN2 append three ones as the new tag. Otherwise HD3 through HD10 plant a directive in the gap before the residual tag and erase its last bit. The same mover now appends $2e+1$ after the already emitted even data run $d'+1$. MPP detects the nonempty $K$ before this directive. MTG3 through MTG6 return to the end. The last two runs have lengths $b=d'+1$ and $v=2e+1$. DL and its loop copy the earlier one across its neighbor by temporarily clearing one source bit, appending a one at the right and restoring the bit, working right to left. DL7 and zB read the parity of the restored source. Since $b$ is even, the same routine next copies $v$ across the new $b$. Since $v$ is odd, zC and AN2 extend the final copy by two. The appended suffix is exactly $b,v,b,v+2$, the two children in order.

RT and RT2 return to the large gap after $K$. SL1 appends one bit to $K$, and SL2 through SL7 shift this run toward the queue until one gap remains. Hence the new aggregate is $K+1$, with the next unread run ready at PF1.

### Main operand, next width and halt

When the main operand is read, the saved $h$ precedes the spare $W$. A positive even return invokes HALFY. The loop makes one marker before the input and consumes two bits at a time. Before each nonfinal return Y5 prepends one bit to the marker, so it has length $Y/2$ after the last pair. Y7 erases the old aggregate. Y9 and Y10 test the parity of the half, halting on odd length. Otherwise Y11 puts one directive bit before the half. The mover appends $Y/2+1$ at the rear, and MPP, seeing only blanks before the directive, selects WIDTH.

WIDTH duplicates the spare run $W$ at spacing three. The last unit of the leading copy is removed and WX4 and WX5 insert a two-bit directive. The mover appends $W$ behind the new main operand and MP1 enters PH on the preserved $W$.

A zero main return is the remaining ZE case. DROP removes the saved $h$ and DRW through DRX clear the emitted queue, leaving only the spare run. START goes left across this run, adds eight ones at its left and enters INIT, which copies the new width at spacing one. The same code gives the initial eight ones on blank tape.

At initialization the tag begins two places after the rightmost width bit. BA is entered eight places to the right of that bit. BA, BB, BC and BD are a specialized seed writer. Numbering the rightmost width bit zero, it uses no position to the left of zero. In precisely 282 steps it preserves bit zero and leaves exactly the interval 2 through 32 filled on the right. It enters IN3 at 2. This fixed computation is separately verified by the checker. The tag thus encodes mark 14. IN3 through IN610 plant the one-bit move directive and four units to the left of the two widths. The mover appends five units and invokes WIDTH. Consequently the trial begins with lengths $W,W,31,5,W$.

All intermediate loops are finite sweeps of positive finite runs, bounded repetitions of such sweeps, or the terminating reversed product.

## Why a linear search works

Try $W=8,16,24,\ldots$ in order, using the same reversed-product arithmetic at each candidate. We prove that **every** trial before $2^m$ fails in finite time. Care is necessary. The action encoded by the reversed length $W$ can have a nonzero row. Arbitrarily adding such actions at the beginning of each scan need not preserve termination.

Fix a candidate $W\le2^m$, take $V=2^s$ least dyadic with $V\ge W$, and work in the ordinary table of width $V$. Put $S=V-W$. Its first moved position is at least three, so in particular it fixes 2. The initial cell of reversed length $W-1$ now represents

$$
                  S\triangleright J=S+1 .
$$

The aggregate is reset to reversed length $W$ at each scan. This implements an extra left action $S$ at the start of every round on **all** cells and on the main position. Indeed for $H$ in $(0,W]$, and an unsplit row of reversed length $d<W$, the new row has reversed length $A=Z(H,d)<H$. The other output lengths satisfy $d'\le A$, $U<A$ and $H'\le H$. The reversal at $H=V$ is interpreted by projection from width $2V$. Thus the arithmetic and the stack reassociation above remain valid in width $V$.

Compare this larger run with the ordinary $D_{14}(2)$ trial at order $s$. A cut records the composite of all previous reads up to that point of the list, including those already made in the current scan. At each cut write the actual history as $\widehat C_i=M_i C_i$ in terms of the ordinary history $C_i$. The corrections of consecutive cuts satisfy $M_i=N_i M_{i-1}$. At the beginning every correction is $S$. Keep the empty cut fixed during a scan. To prepend the extra row, replace every correction, including the empty cut, by $SM_i$. The relation between them persists since $SN_i=(S\triangleright N_i)S$. During the remaining scan the [BLTY comparison lemma, §5](https://github.com/hzyhhzy/laver-table-results/blob/main/blty/finite.md) then applies verbatim. It requires only the ordered corrections and a common list of cuts, which is unchanged by omitting the first split on both sides. In particular every end correction has $S$ as a right factor at every time.

Initially the actual main position is $2=S(2)$. If the position is at least $M_{\rm end}(p)$ for the current ordinary position $p$, the extra row preserves this inequality with $SM_{\rm end}$. Applying the comparison lemma for the rest of the scan gives a pre-subtraction value at least $M'_{\rm end}(Q(p))$ for the ordinary scan $Q$. A saturation in the ordinary calculation forces saturation on the actual side. Otherwise strict increase before saturation propagates the inequality through the decrement, as long as the larger side has not already failed. In particular the larger side cannot stop successfully first.

* For $s<m$ the ordinary trial first fails after finitely many rounds by the single-table estimate.
* At $s=m$ the ordinary trial reaches pre-subtraction position $m-1$ in a finite round. Otherwise all pre-subtraction positions would be at most $m-2$ and projection to order $m-1$ would still yield success. The initial position fits there, since the initial read has value $L(2)=4$ and thus $m\ge5$. When $W<V$ the nonzero $S$ sends $m-1$ to $m$. The retained right factor therefore forces failure no later than this round.
* When $W=V=2^m$ the row $S$ is the identity and the trial is the successful ordinary one.

This uses the actual peak at the least successful order. A one-way comparison of successful trials would not exclude an infinite loop at an intermediate width.

## Time for the unfolded program

Every trial makes a spacing-one copy from the entire $W$-bit run at INIT. As the copying sweeps process the last $W-1$ bits, they cross to the left and return across at least $i$ cells when $i$ bits precede the processed one. The cost is at least $2\sum_{i=1}^{W-1} i=W(W-1)$. The same bound applies independently to the spacing-three copy at WIDTH before the first scan. With $r=2^{m-3}$ trials, the unfolded time is at least twice the sum

$$
 \sum_{j=1}^r 8j(8j-1)
 =\frac{64}6r(r+1)(2r+1)-4r(r+1)
 >\frac{64}3r^3>2^{3m-5}.
$$

The [finite reduction](README.md) preserves at least half the elapsed time. Writing $T$ for the final machine’s halting time, the [numerical proof](schedules.md) now gives

$$
BB(168)\ge T>2^{3m-5}>m>G_9(N).
$$
