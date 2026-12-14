# A 66-state binary machine exceeding the BMS diagonal · [中文版](README.zh-CN.md)

The machine starts in state 0 on an all-zero, two-way infinite tape. With 66 working states and a separate halt exit, it halts after more than $F_{\lim(\mathrm{BMS})}(7)$ moves. Here $B_h=(0^h)(1^h)$, and the short BM4 fundamental sequences give $F_{\lim(\mathrm{BMS})}(7)=F_{B_8}(7)$. Thus

$$
BB(66)\ \ge\ \mathrm{time}(M_{66})\ >\ F_{\lim(\mathrm{BMS})}(7).
$$

Each row gives the state number followed by its instructions on 0 and 1. An instruction such as `1R7` writes 1, moves right and enters state 7. The destination `H` halts. [66-state transition table](BMS-66-x7.tm)

## A three-move replacement

The starting point is maxilism's 67-state machine **BM4-67-x7**, which halts on a blank tape and exceeds the same bound. Consider its named instruction `E10` on 0. At that instant the cell immediately to the left contains 1. Indeed, the only way to enter `E9` is from `E8` by writing 1 and moving left. If `E9` enters `E10`, it immediately moves right onto that 1. The only other entry to `E10` is its own loop, which writes 1 and moves right. [Named instructions](reference-kernel.txt) · [Upstream 67-state construction and proof](https://github.com/maxilism/busy-beaver-research/tree/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/bb-x-2/bm4-milestones)

The original instruction writes 0, moves right and enters `F5`. The replacement uses the known 1 on its left.

| Control | Read | Write | Move | Next control |
| --- | ---: | ---: | --- | --- |
| E10 | 0 | 0 | L | k_hold |
| k_hold | 1 | 1 | R | erase_atom |
| erase_atom | 0 | 0 | R | F5 |

Both paths reach `F5` with the same tape and head position. The last two instructions already belong to the program. If the reference takes $T$ moves and uses `E10` on 0 exactly $k$ times, induction on its run gives $T+2k$ moves for the modified program. This transfers both halting and the strict lower bound.

## Encoding the modified program in 66 states

The certificate assigns each named control $q$ a physical state $\pi(q)$ and a finite set $E_q$ of offsets from the head. The physical tape inverts the logical bit at exactly those offsets. For each instruction that reads $b$, writes $w$, moves $d\in\{-1,1\}$ and goes to $t$, the checker verifies

$$
E_q\mathbin{\triangle}(d+E_t)\subseteq\{0\},\qquad
(\pi(q),b\oplus[0\in E_q])\longmapsto
(w\oplus[-d\in E_t],d,\pi(t)).
$$

The inclusion ensures that the move needs to rewrite only the head cell. The second condition checks that cell's read bit, write bit, direction and destination against the physical table. The start and halt masks are empty. All 153 named instructions pass the check, together covering all 132 entries of the binary table. Each move of the modified program therefore costs exactly one physical move. [Certificate](certificate-66.json) · [Checker](verify66.py)

## Reproducing the finite witness

Run these commands from this directory with Python 3 and Node.js.

~~~sh
python -B verify66.py
node replay66.cjs
~~~

Both runs reach the ten-row seed after 5,634 moves. The reference reaches the 15-column forest witness after 24,627,148 moves. The 66-state table reaches it after 24,639,854 moves. The difference is exactly twice the 6,353 visits to `E10` on 0. The replay compares the entire data tape at 21 field boundaries and verifies all 19 ancestor edges. The simulation proved above applies for the rest of the run. [Replay](replay66.cjs) · [Fixed-index forest bound](../bb68/lemmas/fixed-index.md)

To compare the local reference instructions with the upstream data, pass a copy of the pinned file to `python -B verify66.py --champions-json PATH`. [Upstream machine data at dbf59fa](https://github.com/maxilism/busy-beaver-research/blob/dbf59fa2930e2c01f21978e80c213a74956fbea7/support/verification/bb-x-2/bm4-milestones/champions.json)

## Seeded execution and the 65-state candidate

The 61-state interpreter exceeds $F_{\lim(\mathrm{BMS})}(7)$ when started on ten prepared runs of 27 ones each. Its blank-tape run halts in one move. [Seed layout and proof](seeded-61/README.md) · [61-state transition table](seeded-61/BMS-61-seeded-x7.tm)

The 65-state candidate assigns both the startup counter test and a workspace scan to state 48. After 5,293 moves on the blank tape it reads 0 in that state. The table gives the scanning instruction `0R49` and startup needs `0R20`. Overriding just move 5,294 produces the full seed with the head on its rightmost 1 after 5,634 moves. This earlier candidate requires one external instruction. The [new 65-state machine](../bb64-65/README.md) resolves the conflict and proves $BB(65)>F_{\lim(\mathrm{BMS})}(7)$ from a blank tape. Run `python -B candidate-65/check_open65.py` to reproduce the conflict. [Candidate table and state map](candidate-65/candidate.json) · [Diagnostic](candidate-65/check_open65.py)
