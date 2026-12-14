# II. From free return to the 208-state table · [中文版](machine.zh-CN.md)

[Overview](README.md) · [I. Free return](theory.md) · [Integer rules](integer.py) · [Program](program.lam) · [Table](machine.tm) · [Verification](verify.py) · [Attribution](ATTRIBUTION.md)

We prove

$$
 BB(208)>D^{[256]}(4)>B^{[255]}(2\uparrow\uparrow(2^{2048})).
$$

The left inequality counts binary steps. The right inequality compares integer algorithms. Use $2\uparrow\uparrow0=1$ and $2\uparrow\uparrow(n+1)=2^{2\uparrow\uparrow n}$.

## 1. Counting stamps instead of physical offsets

Write $F(m,h,A)$ for the algorithm in [Part I](theory.md). Put $B(h)=F(2,h,[])$. The second algorithm in [integer.py](integer.py) uses $T(W,m,h)$, starting with $m\ge2$. A row is now $(V,a,k,f)$, with source $V$, birth stamp $a$, level $k$ and map $f$. Its **current label** is $f(a)$. Labels can repeat. Physical rows are retained and traversed in the same order.

* For a row $(V,a,k,f)$ of $W$ and a row $(C,i,l,g)$ of $V$, skip the pair if $f(i)>i$ or $g(i)>i$. Otherwise define $v$ as below, and replace $m$ by $T(V+vW,m^m,k)$. As before, copying composes $v$ on the left of each row map.
* On entering the growth loop do $mh$ iterations, with this number fixed once. Each time save the current $x=m$, set $m=T(W,x,h-1)$ and then append $(W,x,h-1,\mathrm{id})$ to $W$.
* Return $m^m$ using the last counter. The function iterated by the machine is $D(h)=T([],4,h)$.

For the selected pair, $v(x)=x$ if $x<i$. Otherwise start with $x^m$. For each row $(E,j,s,p)$ of $V$, put $y=p(j)$. If $s<l$ and $f(y)=x$, replace the tentative result by $y$. All matches have the same value. Here $m$ is frozen before the return call.

### Synchronization lemma

On every finite call history we can run a parallel position table from Part I. At each growth we use the same number of earlier siblings, with no restriction on that number in the underlying well-founded tree. Preserve the actual rows, including the correspondence of their sources. For each table choose a subset of positions as representatives. Keep the following invariants.

1. In increasing order, the representatives have strictly increasing labels in $[2,m)$. Every row points by its label to a representative with that same label, birth, level and paired source. The representative is therefore unique.
2. The label of a representative is at least its birth, with equality precisely at a native position. Every native is a representative, with an identity map and the unaltered paired prefix for its source.
3. For each paired row write $f$ for its stamp map and $p$ for its position map. A source position $j$ is representative if and only if $p(j)$ is one. For every representative $j$ of label $y$, the label at $p(j)$ is $f(y)$. The position map preserves birth, level and the paired source even for nonrepresentatives.

The empty table satisfies these conditions. On growth the appended row with label $x$ becomes a new native representative. The child's output exceeds $x$, so the next budget covers it. More formally, the structural arguments below apply to any finite history where the budget increases on growth and is replaced by $m^m$ on a return. After establishing descent, well-founded induction supplies these increases for completed calls.

Suppose the guard passes. The inner row has a representative at a position $I$ in its source table's surrounding table $V$. Its label $g(i)$ is at most its birth $i$ and hence equals $i$. Thus $I$ is native. The outer position map $p$ sends $I$ to a representative of the same birth whose label $f(i)$ is again at most $i$. It too is native. Since the sources agree and their length is the native index, $p(I)=I$. This gives a genuine return in the tree from Part I. Conversely, for every eligible native $I$ the actual row there passes the two stamp tests. Repeated labels can only cause additional calls.

Write $P,A$ for the paired position tables of $V,W$, and $u$ for the position return map. Mark the representatives in $P+uA$ by keeping those of $P$ and adding $u(j)$ for every representative $j$ of $A$. This does not introduce new representatives on the left. In fact, for a position of $A$ landing in $P$ the common prefix below $I$ or condition 3 for $p$ gives the equivalence of representative status in both directions. The common prefixes agree also as paired tables because the paired source at the two native positions is the same. The operation $u$ preserves birth, level and paired source on all positions.

For a representative of $A$ of label $x$, the prefix test agrees with $x<i$ by strict order. Outside that prefix, if the position return uses a lower preimage, that preimage is representative by condition 3. The search through all rows of $V$ enumerates exactly all representative labels, with possible repetition. A matching label gives the corresponding position preimage by condition 3 and uniqueness, and this preimage is unique by the injection lemma in Part I. If there is no preimage, the new representative is on the right and has label $x^m$. These labels are strictly increasing and belong to $[m,m^m)$. This proves that $v$ carries labels exactly as $u$ carries representatives.

Every copied row still points to its transported representative, and both directions of condition 3 follow by composition. The right side introduces no native position. This verifies all invariants.

### Comparing the results

Each recursive edge of $T$ now descends in the well-founded tree from Part I. Induct on it, quantifying over the budgets satisfying the invariants. Each return child terminates, and the finite growth loop terminates one child at a time. Every call with input $m$ returns at least $m^m>m$. At a return the new budget dominates every new label, and on growth it strictly exceeds the new birth stamp.

Track the ordinary returns in $F$ using the inner native row itself. They occur in the same order in $T$. The extra calls only increase the counter. At every matched child the input of $T$ is at least that of $F$, so the induction hypothesis and monotonicity of $F$ maintain the comparison. If $h>0$, $T$ then takes at least as many growth children, with matching initial segments. Its last self-power pays for the final increment of $F$. Thus $D(h)\ge F(4,h,[])\ge B(h)$.

## 2. The 256 iterations

The first growth child at height 4 and input 4 is at height 3 with input 4. It has at least two subcalls and a final self-power. Its output strictly exceeds $256^{256}=2^{2048}$. The second growth child is also at height 3. Therefore it takes at least $2^{2048}$ growth steps, each increasing $x$ to at least $x^x\ge2^x$. The first outer result satisfies

$$
                 D(4)>2\uparrow\uparrow(2^{2048}).
$$

By strict increase of $B$ and $D\ge B$, the other 255 iterations give the right inequality claimed above.

### Checking the lambda source

In [program.lam](program.lam), application associates to the left, and a `let` is a lambda applied to its value. Inline the first three closed definitions `I`, `P`, `L`. The remaining `R` denotes the Church numeral 4. A Church numeral $n$ iterates its first argument $n$ times on its second. In particular $m\,x$ on positive numerals represents $x^m$. The predecessor `P` starts with the constant function returning its base. Each step maps $g$ to $h\mapsto h(g(f))$. Applying the result to the identity gives the base after zero steps and $f^{[n-1]}$ of the base after $n>0$ steps. Thus `L y x a b` reduces to $a$ if $x<y$, and to $b$ otherwise, by taking $x$ predecessors of $y$ and iterating the constant-$a$ function.

The table code `w y b c` is a left fold starting at $y$. On a row $(V,a,k,f)$ the step takes the current accumulator $u$ to `c V a k (b ∘ f) u`. The empty table selects $y$. In the source, a variable such as `V` in this description stands for its table code.

* The loops `w n I` and `v u I` use the identity on maps. The two outer `L` tests leave $m$ unchanged on a failed guard. In the successful case `v (m x) I` and the inner tests compute the preimage search of Section 1. The new table folds $V$ first, then $W$ with $b\circ v$ as map transformer. The child starts at `m m`.
* Let $r$ be the result of this first fold. The expression `r (h step)` repeats the continuation transformer `step` exactly $rh$ times. On the current pair $(e,x)$ the next continuation receives $e$ extended by the identity row born at $x$, and the recursive result at $(e,x,h-1)$. Its terminal continuation `\e x. x x` gives the final self-power.
* Self-application `t t` passes the same body to each recursive call. The induction of Section 1 justifies each finite unfolding. The driver `T T (\y b c. y) R` is $D$. Applying `R` to a unary function takes its fourth iterate. Applying this transformer four times and starting at `R` gives $D^{[4^4]}(4)$.

Thus the source applied to distinct free symbols $\sigma,\zeta$ has a finite beta reduction to $\sigma^d\zeta$ with $d=D^{[256]}(4)$. For the power operations both integer arguments that are used as stamps are positive. A lookup at an unused raw index can also be evaluated, since the stored functions are finite compositions of total comparisons, powers and finite folds.

## 3. Counting in the evaluator

Use the normal-order theorem and confluence of the untyped lambda calculus. Head evaluation of the program with $\sigma,\zeta$ as arguments reaches $\sigma$ with exactly one argument if $d>0$. That argument has normal form $\sigma^{d-1}\zeta$. When the count is zero the head is $\zeta$ with no arguments. Continue on the sole argument of each $\sigma$. This visits exactly $d$ successor markers before the last zero marker.

The head evaluator stores a term, its environment and an argument stack. Application pushes a closure for the right child and enters the left child. Abstraction binds the first argument. A variable of index $j$ takes the binding after skipping $j$ entries, starting at the newest. A closure restores its own environment. Unfolding the saved environments interprets these moves as head evaluation with substitution. There is no infinite sequence of administrative moves between head reductions. Applications follow a finite left spine, and following a binding enters a closure from an earlier construction until another reduction is taken.

Both free symbols can now use the same leaf code. If any argument is present it is the unique argument of $\sigma$, otherwise the leaf is $\zeta$. Ordinary applications push only ordinary closures. The two initial leaves are the only bare markers initially on the stack. Consequently when reading a selected closure, the only possible prefixes, including the leading dispatch zero, are `01`, `001`, `00.` and `000.`. The last case consumes one successor and its zero argument. Each of these operations consumes at most one successor. Each takes a positive number of binary steps, and the startup is additional. This proves the strict time bound once the tape implementation is checked.

## 4. Four-letter tape algorithm

The [reference instructions](certificate/reference.txt) have columns for `. 0 1 #` in this order. The dot is blank, the hash is temporary and a dash is an unused branch. A word for a tree is `0` or `1XY` with two trees $X,Y$. All nonleaf trees end in `00`.

Use codes $A=11100$, $E=1100$, $H=100$, $N=10$. Application has code $APQ$, abstraction $EP$, and index $j$ has $N^jH$. Each complete term is a nonleaf tree. An ordinary closure is `1` followed by a term and its environment. An empty environment or a marker is `0`. Binding $X$ in $e$ gives `1` followed by $e,X$ in that order. A round at `D0` starts on the first letter of a term, followed by its environment and the stack from top to bottom, surrounded by blanks. The initial suffix `000` gives the empty environment and the two markers.

| Input | Required result |
| --- | --- |
| $A\,P\,Q\,e\,S$ | $P\,e\,1\,Q\,e\,S$ |
| $E\,P\,e\,X\,S$ | $P\,1\,e\,X\,S$ |
| $H\,1\,e\,X\,S$ | Dispatch the closure at $X\,S$ |
| $N^{j+1}H\,1\,e\,X\,S$ | $N^jH\,e\,S$ |

### Shared scans

**Marking.** `E` marks every 1 with a hash. At a 0 it temporarily marks that 0 as well and sends `F` left over ordinary letters. If an outstanding hash is found, restore it to 1 and use `B` to restore the current 0, then continue. Thus every matched 0 removes the last outstanding 1. A proper tree prefix has at least as many ones as zeros, while the complete tree has one more zero than ones. Precisely the final 0 is unmatched. `F` reaches the dot on the left and dispatches. Write $P^-$ for $P$ without its last zero. Only the last zero has changed, giving $P^-\#$.

**Shifting.** `SHL0` and `SHL1` move left, writing their carried letter and taking up the old one, until a dot or hash is reached. `KY_FIND` seeks the marked end of a tree, erases it and starts `SHL_H` carrying a hash. For a nonleaf tree the preceding letter is 0. A single leaf has a dot just before the hash. After a shift ending at a dot, `SHL_CHK` reads its left neighbour. `SHL_RET` scans right to the hash and `SHL_AFTER` reads the following letter.

**Removing gaps.** With hashes to remove, scan from just beyond the last one to the rightmost blank. If the suffix is nonempty it ends in 0. Erase this 0 and carry it left, shifting the suffix onto the last hash. If empty, simply erase the hash. `REW` goes left. A further hash starts another sweep, otherwise the first blank sends control back to `D0`. Each sweep removes one hash. In all uses, any nonempty intervening segment also ends in 0.

### The four transformations

**Application.** `11100` leaves `..#0.` and starts marking $P$. The `#0.` dispatch erases the hash, shifts the marked $P$ left, then the 0 on the left is erased and it is shifted a second time. On the return scan the two open cells become `1.` and $Q$ is marked. The occupied part is now

$$
 P^-\#\,1\,.\,Q^-\#\,e\,S .
$$

The `1.` dispatch shifts the marked $Q$ left once, and `B` restores its final 0. `E` and `WRITE1` retain that zero, cross the dot and mark $e$. This gives $P^-\#\,1\,Q\,.\,e^-\#\,S$. The `00.` dispatch starts `CZ_C0`, which goes left and inserts the omitted 0 of $P$ before the first hash. Insertion shifts the left part one place. On the way back `SHL_AFTER` sees 1 and starts `CZ_FIND`.

If $e=UV$ and the prefix $U$ has already been duplicated, the invariant while $V$ is nonempty is

$$
 P\,U\,\#\,1\,Q\,U\,.\,V^-\#\,S .
$$

At the dot, move the next letter one cell left, then carry a copy back to insert before the first hash. For the last letter read the marked zero as 0 and leave the hash in place. This yields $P\,e\,\#\,1\,Q\,e\,\#\,S$. The rightward search now encounters a hash instead of a dot. Remove both gaps to get the required word.

**Abstraction.** `1100` leaves `..0.` and marks $P$. The `.0.` dispatch replaces the separator with a hash. `ES` changes the final hash of $P$ into 1. Shifting left with a carried 0 restores $P$ against the previous hash, leaving that new 1 after $P$. The old environment and stack are untouched.

**Index zero.** Reading `1001` leaves `..#.` and starts marking $e$. The `#.` dispatch restores the left hash to 0 and `KZ_WIPE` replaces the dot and marked environment by hashes. Gap removal leaves `0` followed by $X,S$. Dispatch that prefix as in Section 3.

**Positive index.** Delete the first `10`, keep the remaining pairs `10` and erase the final `01` consisting of the last 0 of $H$ and the environment opener. Mark $e$. The `..` dispatch writes a temporary hash, then `KY_FIND` shifts the marked $e$ left once and the temporary hash becomes 0. The return scan crosses the marked end and the gap to mark $X$. Now `#.` restores the final zero of $e$ and starts erasing the marked $X$ and the gap. Removing the hashes has deleted one `10` and precisely one binding.

## 5. The actual binary machine

Use the two-bit encoding

| Letter | `.` | `0` | `1` | `#` |
| --- | --- | --- | --- | --- |
| Bits | `00` | `11` | `10` | `01` |

The [logical entry map](certificate/ports.txt) uses global state numbers. The compatible pairs `GO_R_END/B`, `SHL_DOT/CZ_W0` and `CZ_W1/CZ_C1` are merged in the reference. [verify.py](verify.py) checks agreement and the direction of every entry. An arrival from the left starts on the left bit, one from the right on the right bit.

A row in [windows.txt](certificate/windows.txt) lists the entry, input word, physical offset from the left edge, output word, exit direction and destination. On each word the verifier runs both the four-letter reference and the real binary machine up to the first exit from the stated window or halt. It checks the written word, side of exit, adjacent head position and destination for every nonhalting exit. In a halting window only the halt matters on the physical side. No outside bit is read or changed. The 68 tests cover 124 binary instructions. The longest window takes 18 steps.

Here is why the windows cover all calls made in Section 4.

* The term prefixes are `11100`, `1100`, `1001` or `1010`. In the last case `VAR` reads the remaining `10` pairs and `01`. The four closure cases were checked in Section 3.
* While marking, the only dot cases for `E` are the two blanks after the first shift sequence and the restored zero followed by a blank after the next one. At a left-hand dot the possible contexts for `F` are exactly `#0.`, `.0.`, `1.`, `00.`, `..` and `#.`, as enumerated above. For `00.` use the last two letters of the nonleaf term $Q$.
* `B` also performs the scan to the right end. At the blank end the left neighbour is a 0 or the hash being removed. `CZ_FIND` can encounter a dot only before an unconsumed ordinary letter or the final hash.
* `KY_FIND` starts beyond the separator each time. A nonleaf marked tree ends in `0#`. Only the old environment at a positive index can be a single leaf here, giving `#.#`. When a shift ends at a dot the carried first letter is 1 for a nonleaf. Thus `SHL0` only stops at a hash, while `SHL1` has all four left-neighbour cases. `SHL_RET` passes the final hash followed by a dot or the copying prefix 1.

All other actions are single-letter scans in the certificate. The windows concatenate by the direction and destination checks. This proves the tape invariant for every round.

### Blank-tape startup

There are 133 [binary grammar rules](certificate/grammar.txt) and 75 remaining states, with shared startup and evaluation routines. Rules numbered from 2 concatenate two earlier words, with terminals 0 and 1. The verifier compares a leading 0 followed by the expansion without its final bit to the second bit of every encoded program letter. Independently it executes the complete [table](machine.tm) on a blank tape for exactly 10,980,963 steps. At this instant the head is at 7 in state 157. The entire set of nonzero cells matches the 4,632-bit encoding beginning there, with no other marks. The program used for this check is parsed from its source and its three leading macros are expanded.

Thus we need no correctness assumption about the writer on other texts. Starting from this verified configuration, the preceding argument proves termination and the strict binary time bound.
