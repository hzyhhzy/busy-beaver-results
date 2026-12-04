# A 43-state machine exceeding the BO bound · [中文版](README.zh-CN.md)

[Complete transition table (plain text, 43 rows)](transitions.txt)

$$
BB(43)\ \ge\ \mathrm{time}(M)\ >\ F_{\mathrm{BO}}(8).
$$

Here $BB(s)$ is the greatest halting time of an $s$-state binary Turing machine on a blank, two-way infinite tape. The halt exit is separate from the working states. We use ordinary short BM4 fundamental sequences. In these conventions $\mathrm{BO}=B=(000)(111)$ and $B[n]=D_n=(0,0)(1,1)\cdots(n,n)$. The hierarchy has $F_0(x)=x+1$, $F_{\alpha+1}(x)=F_\alpha^{\,x+1}(x)$ and $F_\lambda(x)=F_{\lambda[x]}(x)$. [Full proof with the transition table (Chinese)](BO-43-proof.zh-CN.md)

## What the machine does

The ordinary descent uses 39 working states. Startup shares some of them and brings the total to 43. After 2,588 binary moves the tape contains the encoded forest $A=D_{14}\frown((14,14))$. It has 16 columns, including two copies of the final pair. The machine repeatedly replaces this forest by its first fundamental-sequence term until the forest is empty. [Transition table](BO-43.tm) · [Startup and encoding certificate](BO-43.json)

Read a two-row matrix in preorder. The first coordinate of each node is its depth and the second is a label $b$. A root has label zero and a child's label is at most its parent's label plus one. To compute $[1]$, delete a final root. For a nonroot of label zero, remove the leaf and append the block starting at its parent. For a leaf of positive label, the block starts at the nearest ancestor of smaller label. Raise every depth in the appended copy by the difference between the leaf depth and this ancestor's depth. The second coordinate is preserved. [Two-row copying rule (Chinese)](lemmas/two-row-rule.zh-CN.md)

The tape records the nonnegative difference $b(\mathrm{parent})+1-b$ in unary between two node markers. This makes both the depth search and the search for a smaller ancestor possible with four logical characters. Their binary codes are $00,10,11,01$ for blank, node marker, closing marker and temporary marker respectively. The seed is the word $O^{30}COO$. After the last root is removed the machine halts in three more moves. [Logical transitions](rules.cjs) · [Tape invariants and termination of each pass (Chinese)](machine.zh-CN.md)

## Why the running time exceeds the bound

Let $g_C(t)$ count zero-column deletions on the descent from $C$ at fixed index $t$, and let $L_1(C)$ count all rounds at index 1. The proof establishes

$$
F_B(8)<g_{D_{11}}(34)\le g_{D_{14}}(1)\le g_A(1)\le L_1(A)\le\mathrm{time}(M).
$$

1. The same-diagonal Hardy comparison gives $F_{D_8}(8)\le H_{D_8}(9)$. The quantitative translation to tree notations uses $k=8$, $m_k=32$, $r=10$, $p=34$ and $t=33$. With these parameters the Hardy value plus three is strictly below $g_{D_{11}}(34)$. The shifts in the argument matter here because the two endpoints use different fundamental sequences. [Numerical substitution (Chinese)](BO-43-proof.zh-CN.md) · [Quantitative translation](lemmas/PROOF.zh-CN.md) · [Shift estimate](lemmas/ADDITIVE-SHIFT.zh-CN.md)
2. Attach a private chain of five zero-labelled nodes to each of the 12 nodes of $D_{11}$. Such a chain provides 65,536 root deletions at index 1. The proof uses 33 of these events to keep 34 working copies, enough to follow one source $[34]$ step. A finite certificate then embeds all 72 nodes of this decorated source into a descendant of $D_{14}$, taking every parent edge to a same-row ancestor chain. It uses 83 positive cuts and 22,303,964 single-column truncations. The fixed-index orbit visits the required prefixes. [Private-chain simulation (Chinese)](fixed-one.zh-CN.md) · [Explicit certificate](diagonal_certificate.py)
3. The seed $A$ is covered by the standard diagonal $D_{15}$, so its fixed-index descent terminates. Each step keeps the prefix preceding its last column, and the width falls by at most one. Its descent therefore visits $D_{14}$. Every zero-column deletion costs at least one binary transition. [Fixed-index cover theorem](../bb68/lemmas/fixed-index.md) · [Hunter's well-ordering theorem](https://arxiv.org/abs/2307.04606)

## Reproduce the finite checks

Run these commands from this directory with Node.js and Python 3.10 or later. Both use only standard libraries.

~~~sh
node check.cjs
python -B diagonal_certificate.py
~~~

The first command checks all 58 defined logical transitions, the blank-tape seed and the halt exit. It compares a complete round with the two-row rule on all 698 nonempty legal forests of width at most five and 500 additional forests. The second reconstructs the 72-node cover twice, once with shared subtrees and once with one byte per second-row depth. It reaches 31,877,012 explicit columns before truncation. The full running-time inequality follows from the paper proof and these finite checks.
