# III. A bound at a specified FGH input · [中文版](hierarchy.zh-CN.md)

[Overview](README.md) · [I. Termination and witnesses](theory.md) · [II. The machine](machine.md)

Write $H(0)=1$, $H(x+1)=2^{H(x)}$ and $B(h)=F(2,h,[])$ in the notation of Part I. In this part a **subscript** on $F$ denotes the fast-growing hierarchy. For the fundamental sequences defined below we have

$$
 B(n)< F_{\mathrm{PTO}(Z_\omega)}(n)<B(16n+19)\qquad(n\ge3).
 \tag{1}
$$

The right inequality holds even for $n<3$. It gives the specific input in the machine bound without estimating the length of an arithmetic proof.

[Lean](lean/README.md) verifies the hierarchy equations, the embedding of provable orders into the union, the numerical estimates and the entire binary computation. The upper bound on the order type in Section 2 is a paper argument. Write $T$ for the union of the root trees identified along their initial segments.

## 1. The order and its fundamental sequences

Take the full tree of finite call paths, keeping the indices even if two children have identical data. Return children come first in execution order, followed at positive height by all growth children in order $0,1,\ldots$. A proper extension precedes its prefix. Otherwise compare the first differing child indices. For a node $X$ write $L_X+1$ for the order type of its subtree including itself. By Part I the tree has no infinite path. The order is a well-order. Indeed, in an infinite descending chain the first child index must eventually stabilize after the root is discarded. Repeating in that subtree gives a path.

The first subtree at $R_{h+1}=(h+1,[])$ is exactly the tree at $R_h$. Identify it with this initial segment and put

$$
 L_X=\sum_{Y\text{ child of }X}(L_Y+1),\qquad
 \operatorname{ot}(T)=\sup_h(L_{R_h}+1).
$$

Thus every cut below $\operatorname{ot}(T)$ is represented by the node immediately after it. At a limit cut this node has infinitely many children. Let $J(X,n)$ list all its returns followed by its first $n$ growth children. At a node without growth use just the returns. If the subtree starts at $\beta$, use

$$
 (\beta+L_X)[n]=\beta+\sum_{Y\in J(X,n)}(L_Y+1)
 \quad\text{at limits},\qquad
 \operatorname{ot}(T)[n]=L_{R_n}+1 .
$$

The sums use list order with multiplicities. These are increasing cofinal sequences, compatible with the initial-segment identifications. Set

$$
 F_0(n)=n+1,\qquad F_{\alpha+1}(n)=F_\alpha^{[n]}(n),
 \qquad F_\lambda(n)=F_{\lambda[n]}(n)\quad(\lambda\text{ limit}).
$$

Brackets in a superscript count iterations. We only need $n\ge2$, where every function increases its argument strictly.

## 2. Identifying the ordinal

Use the supremum of the types of primitive recursive well-orders provably well-ordered in $Z_\omega$, with the nonempty-subset formulation of well-order. One can use recursive presentations with provably total tests as well.

**Upper bound.** Fix $h$. Restrict heights to at most $h$ and all row levels, recursively, to less than $h$. All children stay within these bounds. Maps are finite vectors on their domains. Finite paths and their order are primitive recursive. For each fixed $h$, Section 2 of Part I works in a finite order of arithmetic. Here are details of the coding.

* The induction works for **any progressive predicate** $G$ on bounded legal states. The only inference about $G$ is from all immediate children to the parent. For path well-foundedness take $G(X)$ to say there is no infinite path starting at $X$.
* At each $r<h$ use one relation $A_r(j,T,Z_0,\ldots,Z_{r-1})$ for the slices of level $r$. The first two arguments are numbers, and $Z_s$ has the same type as $A_s$. Write false outside the intended positions. The lower assignment in a test at $T$ is restricted to positions of $T$ at the indicated levels. Restriction, pullback, override and the addition of a single prescribed slice are comprehensions. In the prescription, quantify over all $h$ components of the possible new assignment. The prescription uses $G$ and the passing tests, never the assertion that the new assignment is itself prescribed.
* The two steps at each height are repeated $h+1$ times. The growth argument at a positive height uses ordinary number induction on the number of appended rows. Existence of an assignment for each finite table in this induction suffices. There is no choice of a sequence of higher-type witnesses.

Finite tuples of lower types are convenient here. They are available in the usual pure finite types by lifting lower types by singleton, using tagged disjoint copies for the coordinates and taking their union in a set one type higher. At level zero use number pairing. More explicitly, injections of finitely many copies into a pure type are given on numbers by pairing and on sets by coding the members with one fixed tag and adjoining a separate marker carrying the copy index. The marker also distinguishes empty sets. Substitution uses extensional equality. All these operations require only finitely many types for fixed $h$.

A descending chain of paths would give an infinite path by the stabilization argument, using number comprehension and least indices. Equivalently, from a nonempty subset without a least path one recursively chooses a smaller member by least numerical code. Thus $L_{R_h}+1\le\mathrm{PTO}(Z_\omega)$ for every $h$.

**Lower bound.** Here is a direct embedding, independent of growth rates. We use arithmetic presentations on the natural numbers. A comparison $j\prec i$ is given by a bounded numerical test with an existential certificate. A presentation on a recursive subdomain can also be used by restricting the set in the least-element statement to that domain, or by placing all the unused numbers after it in natural order.

Say that $i$ **fits** at a node $X$ if each $j\prec i$ fits at some child, which may depend on $j$. Equivalently one may also allow a fit to move to a parent. Indeed a fit for $i$ supplies a fit for each predecessor at a child, and a fit below a child can itself move up to that child. The two rules of [FitsBelow](lean/Worlds.lean) make this explicit. If $i$ does not fit at $X$, some $j\prec i$ fails to fit at every child.

A proof of well-order refutes the existence of a nonempty set $E$ with no least element. Apply the refutation argument of Part I in a second mode. Retain the numerical budget $x\ge2$, but remove the output cutoff. A world now carries a set $E$ whose members do not fit at its node. An extension can enlarge $E$. A saved prefix used for membership must have its set contained in the current one. Both growth and return preserve the old set, since a fit moves up. The budget can be increased arbitrarily. Give the forcing semantics one fixed set name with membership $i\in E$, unchanged in transport. It persists by inclusion and is restored automatically. All ordinary names, induction, cuts and comprehension work as before. In particular the proof uses only finitely many ranks and a fixed amount of height.

For a sufficiently large $c$, suppose $i$ fails to fit at $R_{c+2}$. Take growth child $c$, with $c$ public positions, a budget covering $c$ and $i$, and $E=\{i\}$. Save once at height $c$. In any extension proposing a least $a\in E$, the saved row permits a return at the rank required by the inner negation. This produces an actual child. Since $a$ did not fit, some $b\prec a$ fails at every child. Add $b$ to the set there, increasing the budget to cover $b$ and a certificate of the comparison. This contradicts the proposed minimality. The two formulas now hold together at the saved world, contradicting the refutation. Thus every element fits at the **same** root. See [OrderProof.lean](lean/OrderProof.lean).

Map $i$ to the least path whose endpoint fits $i$. If $j\prec i$, a child of this endpoint fits $j$ and precedes that path. The map is strictly increasing, hence an embedding for a linear order. [Embedding.lean](lean/Embedding.lean) and [UnionOrder.lean](lean/UnionOrder.lean) prove this and show that the image is bounded in the union. Together with the upper bound this identifies the union with $\mathrm{PTO}(Z_\omega)$.

## 3. The function of a complete subtree

Let $g$ be the function at the cut just before $X$. Write $T_X g$ for the function just after $X$, and $T_A g$ for applying the transformations of a list $A$ from left to right. Thus $T_{[]}$ is the identity and $T_{AX}g=T_X(T_Ag)$. Define

$$
 v(y)=(T_{J(X,y)}g)(y),\qquad (T_X g)(m)=v^{[m]}(m).
$$

The first equation gives the function immediately before the root of this subtree. If there are finitely many children, the whole list is used. Otherwise each evaluation takes the fundamental sequence at its **current** argument. The second equation adds exactly one successor. In particular, writing $s(x)=x+1$,

$$
 F_{\mathrm{PTO}(Z_\omega)}(n)=(T_{R_n}s)(n). \tag{2}
$$

[Segments.lean](lean/Segments.lean) proves that a finite list of completed siblings cuts off an empty segment or a segment with a last point. [Equations.lean](lean/Equations.lean) proves the zero, successor and cofinality conditions for these cuts in the single union order.

Here is one direction of the numerical comparison. Suppose $g(x)>x$ for $x\ge3$. By induction on $X$, $T_Xg$ has the same property and

$$
 F(g(n),X)\le (T_Xg)(n)\qquad(n\ge3),
$$

where $F(m,X)$ is the counter of Part I. Indeed the induction hypothesis composes along lists by monotonicity of each counter in its input. The first application of $v$ pays for all returns, so its result $y$ is at least the counter $b$ just before growth. The second application at $y$ includes the first $b$ growth children and starts them with at least $b$. The third covers the final increment. There are $n\ge3$ applications. Taking $g=s$, strict monotonicity of the counter gives $B(n)<(T_{R_n}s)(n)$. This is [Lower.lean](lean/Lower.lean).

## 4. Paying for the hierarchy with a linear change of height

We prove the other direction at **every input**, with $C(k)=16(k+1)$,

$$
 (T_{R_n}s)(n)<B(C(n)+3). \tag{3}
$$

Use the numerical worlds of Part I with $L=t=c\ge5$. Write $W\to_d V$ when a rank $d$ extension exists, and $W\subseteq V$ for an extension by the identity. We require the maps to preserve the histories of Part I, Section 1. The extensions constructed there have this property. An identity extension can be used at every rank.

### 4.1 Three propositions about a world

For a numerical predicate $A$, a function $g$ and a node $X$, use the following definitions.

$$
\begin{aligned}
 Q_W(A)&\iff \forall V\,(W\to_1 V\Rightarrow
                 \forall m\le x_V\, A(m)),\\
 P_W(g)&\iff \forall V\,(W\to_3 V\Rightarrow
   \forall A\,(Q_V(A)\Rightarrow\exists U\,(V\to_2 U\land Q_U(A\circ g)))),\\
 G_W(X)&\iff \forall V\,(W\to_5 V\Rightarrow
   \forall g\,(P_V(g)\Rightarrow\exists U\,(V\to_4 U\land P_U(T_Xg)))).
\end{aligned}
$$

They persist at ranks 1, 3 and 5, respectively. Suppose $V$ has a row saving $W$ at height $k$. To establish any of the three at $V$, it suffices to verify the part after the outer implication at **all identity extensions of $W$ of height $k$**. Indeed, restore the saved row at public position 0, 2 or 4 after the proposed extension. This costs one rank, so the incoming hypothesis still holds and the resulting extension composes at the required output rank. For $Q$ use that the budget never decreases.

For example $P_V(s)$ holds after a save at height at least 4. Use the preceding rule for $P$, save once again, and use it for $Q$. The restored height is at least 3. Raising the budget from $x$ to at least $2^x$ lets the old $Q(A)$ supply $A(m+1)$ for every $m\le x$.

**Finite batches.** At height $k+1$ with budget $x$, a chain of $l<x$ steps can use the $l+1$ growth siblings at height $k$. Each new sibling saves its predecessor. All contain the original table and can keep budget $x$. We need two instances.

* Given $P_W(g)$, process a list of length $l$ by maintaining $P$ for the transformation by its first $j$ members. At a step, use the saved preceding sibling and the rule for $P$. At the restored world, obtain $G$ for member $j$ by a rank 5 extension. The preceding $P$ travels there, $G$ gives the next $P$ after a rank 4 extension, and applying that $P$ to the transported $Q(A)$ gives the desired rank 2 conclusion.
* Given $Q_W(A)$, maintain $Q$ for the predicate $i\mapsto A(v^{[j]}(i))$. At a restored world for the next $Q$, it is enough, for the current $i$, to obtain by a rank 1 extension some $P(f)$ with $f(i)=v(i)$. Apply $P(f)$ to the previous predicate and read it at $i$. This gives $A(v^{[j]}(v(i)))$. Thus $m<x$ such steps suffice for $A(v^{[m]}(m))$, even if the intermediate arguments are much larger than $x$.

These are the two inductions in [Obligations.lean](lean/Obligations.lean).

### 4.2 Representing a small table in a world

A position of the small table has a representative consisting of an index in the world and a saved list of earlier representatives. Transport changes only the index. The following invariant is recursive on the source tables.

1. Every index lies beyond the first $c$ public positions. A small level $k$ is represented at level $C(k)$. At a native small position the representative is native and its saved list agrees with the current representatives of all earlier positions, whose indices are strictly smaller.
2. For every small row $(k,U,f)$, a world $V$ of no larger budget represents $U$ by a list $\beta$. The current world contains a row $(C(k),V.A,b)$. If $\alpha$ is the current list, then $\alpha(f(j))$ equals $\beta(j)$ transported by $b$ for every $j$ in $U$.

The empty table qualifies. Growing by $j<x$ rows of level $k$ is possible from any height above $C(k)$. Descend to $C(k)+1$ and use growth child $j$. Induction through the preceding siblings supplies a representative for each new row with its full earlier list.

For a return at $i$ in $U$, the two representatives at $i$ are native. Since $f(i)=i$, condition 2 and preservation of source length imply that $b$ fixes the representing index. Their lists agree, so all representatives strictly before $i$ agree too. Return at this index in the world. The new height is $C(k)$ and the extension has rank at least $c$. For the new small table take $\beta$ on the restored prefix and the transported $\alpha$ on the copied suffix. This assignment commutes with the return map in its three cases. Earlier indices are fixed by the common prefix, lower-level matches are undone since $C$ is strictly increasing, and fresh copies use the suffix. Injectivity and the fixed public positions keep the new indices outside the public prefix. No copied position is native. This proves the invariant for all rows, including the copied ones. See [Proxies.lean](lean/Proxies.lean) and [Mirrors.lean](lean/Mirrors.lean).

### 4.3 Accounting for one node

**Claim.** Suppose $W$ represents the table of $X=(h,A)$, with $|A|\le x_W$ and height at least $C(h)$. Then some identity extension of $W$ satisfies $G(X)$.

Induct over the full child relation. Save three times, using the rules for $G$, $P$ and $Q$ in turn. At the last restored world the task is to prove $A'(v^{[m]}(m))$ for the incoming predicate $A'$ and a number $m$ within budget. Raise once so $m$ is strictly below budget. Use the second batch of Section 4.1 to perform $m$ iterations.

For the argument $i$ in one of those steps, the function required there is $f=T_{J(X,i)}g$. With current budget $x$ we have $i,|A|\le x$. Raise twice. The new budget is at least $2^{2^x}>x^2+x$. The list has at most $|A|^2+i$ members. Return tables have size at most $2|A|$ and growth tables at most $|A|+i$. The first batch of Section 4.1 now processes this list. It needs $G$ for each child.

At this point three saves, one raise, one batch, two raises and one batch have spent eight height units. A growth child at height $h-1$ has room because $C(h)-8>C(h-1)$. A return recovers exactly $C(k)$ for its own row level $k$, however large. Section 4.2 gives the represented child, and the induction hypothesis then supplies $G$ at the required extension rank. This proves the claim.

For (3) take $q=B(C(n)+3)$ and $c=C(n)+1$. Part I, Section 6 supplies a world of height $c$ and budget at least $n$. Save once to obtain $P(s)$ at height $C(n)$, apply the claim to the empty table at $R_n$, then use $Q(i\mapsto i<q)$, true in every world. Read at $n$. This gives (3), proved as [Fast.direct](lean/Funding.lean).

## 5. The 255 iterations

For $n\ge8$, $C(n)+4\le2^n\le H(n)$. The first inequality follows by induction from $n=8$, the second from $H(n-1)\ge n$. For $h\ge3$ the second growth child in $B(h+1)$ starts at $B(h)$ and exceeds $H(B(h))$. It has at least $B(h)$ growth children, each of height at least 2, so each replaces the current $x$ by more than $2^x$. Monotonicity and (3) now give

$$
 H(F_{\mathrm{PTO}(Z_\omega)}(n))<B(H(n)).
$$

All the hierarchy functions used here preserve or increase the argument. Therefore the inequality iterates. With $D$ the accelerated driver of Part II and $8\le n\le 2^{2048}$, [BB208.lean](lean/BB208.lean) proves

$$
\begin{aligned}
 BB(208)&\ge\mathrm{time}(M_{208})>D^{[256]}(4)\\
 &> B^{[255]}(H(2^{2048}))\\
 &\ge H\!\left(F_{\mathrm{PTO}(Z_\omega)}^{[255]}(n)\right).
\end{aligned}
$$

The first round supplies the tower. Setting $n=255$ and dropping the outer tower gives $BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255)$.
