# Fixed-index BMS comparison · [中文版](fixed-index.zh-CN.md)

Write $s_M(n)$ for the number of zero-column deletions when $M$ repeatedly takes the ordinary BM4 index $n$. Set $e_0=1$ and $e_{k+1}=2^{e_k}$. The linked local proofs of the lemmas are in Chinese.

## 2. Parent coordinates, ancestor covers and termination

For the auxiliary matrices, recovering a parent table from its chain depths must give the specified parent table again. An ancestor in a higher row must also be an ancestor in each lower row.

A cover is a strictly increasing map of columns taking the last source column to the last target column. In each row, it sends every parent edge to a nonempty ancestor chain in the same target row. The target may have additional rows and columns. Before synchronizing an original `[n]` copy, lower the last column finitely often to prepare the control row and the cut point. All other selected ancestor relations survive. With the prefix and the coordinate bounds fixed, each preparation step strictly decreases the final column in lexicographic order. Once the control is in place, the original BM4 parent formula checks the edges crossing each copy boundary.

If $N$ covers $M$ and the target's descent at the fixed positive index terminates, then

$$
d_n(M)\le d_n(N),\qquad s_M(n)\le s_N(n)\qquad(n\ge1).
\tag{3}
$$

A terminating descent at a fixed positive index visits each prefix it needs. Every step retains the prefix obtained by deleting the final column, and the width drops by at most one. Thus every `[0]` used in preparation can be realized by following the fixed-index descent to that prefix. Each successor deletion in the source accounts for at least one successor deletion in the target.

The preparation and copy-boundary arguments are proved in Sections 2–5 of the cover proof. The quantitative version proves the fixed-count and row-for-width inequalities. [Covers of nonstandard matrices](canonical-covers.zh-CN.md) · [Quantitative ancestor covers](counting.zh-CN.md)

## 3. An exact translation from FGH to Hardy

Let $Z$ be a zero column. Form $W(M)$ by prepending $Z$ and adding one to row zero of each original column. The original parent formulas give

$$
W(0)=Z,\quad W(MZ)[n]=W(M)^{\frown(n+1)},\quad
W(M)[n]=W(M[n])\quad(M\text{ has a nonzero last column}).
\tag{4}
$$

The copies in (4) are independent blocks. Well-founded induction on the standard source $M$ proves that the target Hardy computation terminates and that

$$
H_{W(M)}(x)=F_M(x).
\tag{5}
$$

At a successor the $x+1$ blocks are evaluated from right to left. The next block receives the actual output of its predecessor, which realizes iteration at a changing input. [Proof of the identity](hardy-identity.zh-CN.md)

## 4. A one-row forest simulates changing indices by a fixed index

Form $\Sigma(M)$ by prepending a zero column, shifting the old rows up one level and placing a consecutive parent chain $1,2,\ldots,|M|$ below them. Set

$$
K(M,x)=s_{\Sigma(MZ^x)}(1).
$$

If the last forest vertex is not a root, the target's fixed `[1]` step commutes with a single forest step, vertex by vertex. At a root the target produces a new copy of the original bad block and transports the remaining forest beyond it. The parent map identifies each new block with the next original BM4 copy. Skipping the frozen forest columns gives a cover aligned at the final column.

A chain forest of length $x$ produces $e_x$ bad blocks. Since $e_x\ge2x$, we can retain $x$ parameter columns again. Consequently

$$
K(MZ,x)=K(M,x+1),\qquad
K(M,x)\ge K(M[x],x)\quad(M\text{ has a nonzero last column}).
\tag{6}
$$

Follow (6) along the terminating Hardy computation. At its final parameter $y=H_M(x)$ we have

$$
K(0,y)=s_{\Sigma(Z^y)}(1)=e_y.
$$

We obtain the stronger estimate

$$
K(M,x)\ge e_{H_M(x)}.
\tag{7}
$$

The forest proof gives the root template, the two local steps and the exact parent of every copy. The tower $e_y$ used in later feedback comes from this terminal forest calculation. [Forest construction](forest.zh-CN.md)

[Atlas](https://github.com/hzyhhzy/laver-table-atlas/blob/788199b7fa10a0eb4187da18b473613eb6fa42fe/laver_table_lower_bounds/common/bms-fixed-index.md)
