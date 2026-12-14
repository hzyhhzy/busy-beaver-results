# Blank-tape BMS machines with 64 and 65 states · [中文版](README.zh-CN.md)

The two main tables give the following running-time bounds.

$$
BB(64)>F_{\lim(\mathrm{BMS})}(6),\qquad BB(65)>F_{\lim(\mathrm{BMS})}(7).
$$

We use the ordinary short BM4 fundamental sequences. Write $B_h=(0^h)(1^h)$, with $F_{\lim(\mathrm{BMS})}(x)=F_{B_{x+1}}(x)$. The [hierarchy conventions and bounds by state count](../bb68/README.md) apply throughout.

Each machine starts in state 0 on a two-way infinite tape of zeros. Each row lists the state number and its instructions on 0 and 1. For example, `1R6` writes 1, moves one cell right and enters state 6. The separate halt exit `H` does not count as a working state. $BB(s)$ is the maximum halting time for $s$ working states and two symbols.

| Working states | Strict lower bound | Transition table | Map from named controls to states |
| ---: | --- | --- | --- |
| 64 | $F_{B_7}(6)$ | [Main table](BMS-64-x6.tm) | [Certificate](certificate-64-x6.json) |
| 65 | $F_{B_8}(7)$ | [Main table](BMS-65-x7.tm) | [Certificate](certificate-65-x7.json) |
| 64 | $F_{B_5}(4)$ | [Earlier variant](BMS-64-x4.tm) | [Certificate](certificate-64-x4.json) |

The proof uses BM4 well-foundedness and the repository's fixed-index comparison lemmas. [verify.py](verify.py) checks every instruction and the complete first copy. [replay.cjs](replay.cjs) independently runs the physical tables through the finite witnesses in Section 5. Neither check requires the solver used to find the state maps. The argument below applies to the remaining computation. Minimality of 64 states is open here.

## 1. Reference program and parameters

We use the [named program](../bb66/reference-kernel.txt) from [maxilism's BM4-67-x7](https://github.com/maxilism/busy-beaver-research/tree/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/bb-x-2/bm4-milestones), also used by the [66-state machine](../bb66/README.md). A named control can have just one defined input. The functions `model` and `rewrite` in [verify.py](verify.py) specify the exact changes.

First adjust the unary printer. Let $v$ be the multiplier, $s$ the number of positions skipped on the first pass, and $n,u,k$ the `literal` indices for the initial tally, threshold and seed field. In the reference program, `literal_1` writes a marker 0 and enters `mul` at index $s+1$. A full pass starts when `d1` reads 0. It writes 1 and runs `mul_2` through the instruction at index $v-1$. The last instruction writes 1 and moves left to `d2`, which scans back to the marker and fills it with 1. Then `d0` tests for another tally unit.

Starting at literal index $j$, count the initial tally, first restored marker, shortened first pass, remaining $j-1$ passes and final bit written by `d0`. This gives the printed length

$$
P(j)=(j-1)+1+(v-1-s)+(j-1)(v-1)+1=vj+1-s.
$$

| States, input | $v,s$ | $n,u,k$ | $P(n),P(u),P(k)$ | $H$ | $K$ | $T$ | $\delta$ |
| --- | --- | --- | --- | ---: | ---: | ---: | ---: |
| 64, 6 | 8,5 | 2,3,4 | 12,20,28 | 9 | 22 | 19 | 14 |
| 65, 7 | 5,3 | 3,4,6 | 13,18,28 | 10 | 22 | 17 | 12 |
| 64, 4 | 6,3 | 2,3,4 | 10,16,22 | 7 | 16 | 15 | 10 |

Here $H=P(n)-3$, $K=P(k)-6$, $T=P(u)-1$ and $\delta=T-5$. The seed contains $H$ runs of $K+5$ ones separated by single zeros. Section 2 checks the exact startup tape. The field loop uses the printer only to produce a threshold run of width $T+1$.

## 2. Eliminating the startup test

The [earlier 65-state candidate](../bb66/candidate-65/check_open65.py) required one override at move 5,294. The new tables send `te_eat` directly to `locate_active_test` after erasing a tally unit. On 1, both the old `tally_test` and its replacement enter `locate_active`. On 0, the replacement takes a path normally used to finish a copy.

Call this last zero position 0. Position 1 holds the first 1 of the oldest seed field. The tape to the left is blank. The following trace gives positions before each move.

| Position | Control | Read | Write | Move and destination |
| ---: | --- | ---: | ---: | --- |
| 0 | `locate_active_test` | 0 | 0 | R `home_mode` |
| 1 | `home_mode` | 1 | 1 | L `finish_copy` |
| 0 | `finish_copy` | 0 | 0 | L `past_sep` |
| −1 | `past_sep` | 0 | 0 | L `fuse_a` |
| −2 | `fuse_a` | 0 | 1 | L `fail_end` |
| −3 | `fail_end` | 0 | 0 | L `parity0` |
| −4 | `parity0` | 0 | 0 | R `D6` |
| −3 | `D6` | 0 | 1 | R `first_erase` |
| −2 | `first_erase` | 1 | 1 | R `length_test` |
| −1 | `length_test` | 0 | 1 | R `N5` |
| 0 | `N5` | 0 | 0 | R `N6` |
| 1 | `N6` | 1 | 1 | R `N5` |

Both paths reach `N5` at position 2. The new one takes twelve moves instead of two and places an extra empty slot `111` at the old end. To free the 0 branch of `D6` for this purpose, `D5` on 0 moves left to a new named control `X`. On 0, `X` moves left to `D6`. Section 3 accounts for every use of `D6` during the field loop.

The checker runs each parameterized reference and its physical table from blank. Positions are relative to the starting head position. Times are measured from startup.

| States, input | Reference seed | Physical seed | Head at seed | Reference after first copy | Physical after first copy |
| --- | ---: | ---: | ---: | ---: | ---: |
| 64, 6 | 4,285 | 4,295 | 261 | 219,297 | 219,723 |
| 65, 7 | 5,634 | 5,644 | 290 | 252,000 | 252,474 |
| 64, 4 | 2,391 | 2,401 | 161 | 87,939 | 88,185 |

The seed tapes agree up to the extra empty slot. After the first copy, the whole tape, absolute head position and logical entry `next_field` agree exactly. The extra slot saves four padding moves through `create_second`, `create_third`, `pad_back` and `pad_first`. This leaves six of the ten extra startup moves, plus two moves per `E10` detour in Section 4.

## 3. The field loop

Fields are listed newest first, starting at the right end of the tape. A field of width $w$ is a run of $w$ ones. Adjacent fields have a single zero between them. At `next_field` the head is on the rightmost 1, or it reads 0 and halts on the empty tape. Width 3 represents an empty slot and is deleted along with its separator.

A nonempty slot has width $d+5$ for a positive even span $d$. After removing it, call the remaining widths $v_0,v_1,\ldots$. Pad the old end with empty slots as needed to obtain at least $d+1$ entries. The new list is

$$
(b_1,\ldots,b_{d-1},v_0,v_1,\ldots),\qquad
b_i=v_i+d\,\mathbf 1_{\{v_i\ge T+d-1-i\}}.
$$

Here is the control argument for this formula. Workspace registers below are given in physical left-to-right order.

1. **Mark the stopping point.** The four reads through `read4` erase four bits. The threshold printer and `template_or_data` leave $1^d\,00\,1^{T+1}$. The scans `C6` and `find_end` cross the span and $v_0$. The machine changes the second 1 of $v_0$ from the left to 0, leaving $1\,0\,1^{v_0-2}$ as a stop marker.
2. **Locate the oldest source.** `D2` and `D3` erase the rightmost 1 of the current source field, forming a cursor `00` with its separator. At the blank end the padding path creates a marked field of width 3. Starting on the second cursor cell, `D4` and `D5` find the first double zero to the right. Immediately before this pair lies the nonempty remainder of the span counter. `D6` removes one unit. If any units remain, `D8` and `D1` find the cursor, restore the erased bit and move the cursor one field toward the old end. After $d$ units it marks $v_d$. In particular, when `D5` reads 0 the next two cells to the left are 0 and 1. The new control `X` performs the old single iteration of `D6` on 0.
3. **Prepare the workspace.** `restore_span` and the following scans create three nonempty runs of widths $(d+2,B,1)$, initially $B=T+1$. `F1` and `F2` locate the cursor. The machine restores it and tests the second bit of the field on its right. An ordinary field has at least three ones. An isolated 1 signals cleanup. The fields are copied in order $v_{d-1},\ldots,v_1$.
4. **Transfer a field.** Erasing the source leaves $v_i+2$ zeros including both separators. `F5` and `F6` scan past single separators to the double zero at the workspace end. `F7` appends one unit to the temporary output. The return path through `E6` to `E10` restores the source from the right, one unit at a time. A double zero followed by a nonempty run remains on the right of the restored segment. `E9` detects contact with the old run on the left. This gives $v_i$ ordinary transfers.
5. **Add the span when required.** `tick_a` and `tentative_b` shift the boundary between the middle and right registers one cell left. Each transfer decreases the middle register and increases the right register by one until the middle register reaches 1. The change from 2 to 1 triggers a nested transfer at `advanced_test`. Further attempts are undone by `tick_after`, `undo_b` and `undo_a`. The nested transfer keeps the first span bit and erases the remaining $d+1$ bits, giving $d+2$ zeros with the separator. The same restoration loop outputs $d$ units. A zero immediately before the single retained bit selects `k_cross` to restore the last missing bit. An ordinary source has at least two ones on the left, so `selected_end` restores its single separator. The output gains $d$ exactly when $v_i\ge B-1$.
6. **Move the output into place.** `fuse_a` combines the middle and right registers into one of width $B+2$. `fail_end` crosses this run. The parity scan first encounters an even span register of width $d+2$. At its left separator `parity0` sends `D6` right onto the first 1 and `D7` then sees the separator. All later passes over the register see odd width $d+1$ and take the `parity1` exit. In each pass `restore_span` fills one bit and opens the next separator, `ws_one` and `ws_zero` move the following separators right, and `new_a_or_take` consumes the first temporary bit. This extends the settled output by one, preserving widths $d+1,B+2$ until the last pass. While output remains, `amount_rem` returns via `gap_1`, `gap_2` and `next_T`. At exhaustion `seed_A` restores the single-bit right register and `terminal_T` shifts the other boundary right. The workspace now has widths $(d+2,B+1,1)$. This and step 2 account for both entries into `D6` in the field loop. Both read 1 after the rewrite.
7. **Clean up.** By field $i$, the middle register has advanced $d-1-i$ times. Hence $B-1=T+d-1-i$. At the stop marker `length_test` restores the missing bit. The three remaining widths are $(d+2,d+T,1)$. Read from the right, their parities are odd, odd and even. `wipe_even` and `wipe_odd` therefore erase exactly these runs and return to `next_field`. The indicated markers bound the scans and all transfer counts are finite.

## 4. Sharing binary states

**Complement the printer's return path.** The printer marks the left end of the return sweep with 1, writes zeros in the interior and leaves the rightmost turning bit at 1. On 0, `d2` writes 1 and continues left. On 1 it writes 1 and moves left to `d0`. This restores the original run in the same number of steps. The complemented interval can be arbitrarily long.

**Reuse a cell on an immediate return.** On 1, `new_a_or_take` now writes 1 before moving right. Both branches of `amount_rem` return left, so `seed_A` and `gap_1` read 1 and then perform their original writes and moves. In the 65-state table `F2` on 0 likewise writes a temporary 1. Both branches of `source_or_boot` return right, so `real_source` and `te_2` read that 1.

**Return through `E10`.** The first bit seen by `E10` was just written as 1 by `E8` before `E9` moved right. The loop in `E10` moves right over ones. Thus its left neighbor on reading 0 is always 1. The 65-state and earlier 64-state tables replace `0R F5` by `0L k_hold`, `1R erase_atom` and `0R F5`. This costs two extra moves.

**Share the erase scan in the 64-state table for input 6.** The new `d1` and `erase_atom` both erase ones while moving right. On 0 their shared state writes 0 and moves right to `mul_2`. The printer encounters fresh blank tape and continues on 0. In the ordinary and nested transfers the separator after the erased run is followed by 1, so `mul_2` on 1 performs `1R F5`, the reference's first move in `F5`.

The call from `E10` needs a separate check. By step 4 of Section 3, when `E10` stops at position $a$, the four cells from $a-1$ read `1001`. The reference reaches `F5` at $a+3$ via `0R F5`, `0R F6` and `1R F5`. The new path is `1L k_hold`, `1R d1`, `0R d1`, `0R mul_2` and `1R F5`. It restores the temporary 1 at $a$ to 0 and reaches the same configuration two moves later.

In this table state 34 implements both `next_field` and `gap_1`. The latter has a 1 just written on its right by `amount_rem`. A field entry has a blank on its right. Only the replay monitor uses this distinction.

**Check the quotient.** For every rewritten instruction $(q,b)\mapsto(w,d,t)$ and state map $\pi$, the checker verifies the physical entry $(\pi(q),b)\mapsto(w,d,\pi(t))$ with a separate halt exit. The maps cover all 128, 130 and 128 entries respectively in the order of the first table. The reachable inputs established above let us apply this check inductively to every move.

The 65-state table uses the same parameters and two-move `E10` detour as the [66-state table](../bb66/README.md). Their logical computations agree after the first copy. The total running time of the 65-state table exceeds that of the 66-state table by exactly six moves.

## 5. BM4 projection, termination and running time

Slot $KJ+r$ represents row $r$ of column $J$. Only $0\le r<H$ can carry a parent. Let the controlling slot have parent column $c$ and span $d=K(J-c)$. Suppose source slot $Kj+a=KJ+r-1-i$ has parent $p$ and width $K(j-p)+5$. Substitution in Section 3 gives the exact test for adding $d$.

$$
Kp+a\le Kc+r-\delta .
$$

All tables satisfy $H\le\delta\le K-H+1$. If $p<c$, the left side is at most $Kc-K+H-1$, so the test succeeds. If $p\ge c$, it is at least $Kc$ and the right side is strictly smaller. Thus a copied edge crossing the cut keeps its old parent. Every other parent shifts with the copied block. Width 3 never passes the test, so unused rows stay empty.

After projection onto columns a copy contains ordinary $M[1]$ and can retain the lowest $\max(0,r-1)$ rows of the second seam. For $r=0$ the omitted top padding slot is empty. Obtain this projection from $M[2]$ by truncating columns and dropping excess high edges on the last column. To lower a high edge, take ordinary $[1]$ and truncate back to the old width. Lower rows stay fixed and the highest parent retreats along its chain. Each copy therefore gives a strict BM4 descent. Empty-slot deletions between copies are finite. [BM4 well-foundedness](https://arxiv.org/abs/2307.04606) implies halting.

Treat the lazily supplied root as padded from the start. A step preserves the prefix obtained by deleting the old last slot, and the slot count decreases by at most one. The extra seam eventually disappears in the terminating run. Thus the computation passes through the prefixes needed for ordinary fixed $[1]$ descent. At most the final root deletion can go uncounted. See [canonical covers](../bb68/lemmas/canonical-covers.zh-CN.md) and the [fixed-index comparison](../bb68/lemmas/fixed-index.md).

Let $Z$ be an empty column. The operation $W$ prepends a zero column and increments the old bottom row. The operation $\Sigma$ prepends a zero column and adds a bottom parent chain. The fixed-index lemma gives at least $e_{F_{B_{x+1}}(x)}$ empty-column deletions for $\Sigma(W(B_{x+1})Z^x)$, where $e_0=1$ and $e_{m+1}=2^{e_m}$. A strictly increasing column map sending last to last and each source edge to a nonempty ancestor chain in the same row transfers this lower bound to the target. Starting at column 1, the required edge counts are $1,2,x+2$ followed by $x$ ones. Every edge goes to the preceding column. Column numbers start at zero.

| States, input | Copies | Empty slots deleted | Moves to witness | Image columns | Edges checked |
| --- | ---: | ---: | ---: | --- | ---: |
| 64, 6 | 7 | 13 | 22,499,793 | 2,3,5,6,7,8,10,11,12,14 | 17 |
| 65, 7 | 7 | 13 | 24,639,860 | 2,3,5,7,8,9,10,11,12,13,14 | 19 |
| 64, 4 | 6 | 9 | 4,364,761 | 1,2,4,5,6,8,9,11 | 13 |

The replay checks the field formula against both the reference and physical tapes at every field boundary through these witnesses. The lower bound on the remaining computation, even after subtracting one deletion, strictly exceeds the claimed FGH value.

## 6. Reproduction

Run these commands in this directory using Python 3 and Node.js. Both scripts use standard libraries and read the shared reference in `../bb66`. The replay limits each instance to 50 million moves. It also tests an empty-slot deletion and six separate copies with widths just below, at and just above the threshold.

~~~text
python -B verify.py
node replay.cjs 64
node replay.cjs 65
node replay.cjs 64 4
~~~
