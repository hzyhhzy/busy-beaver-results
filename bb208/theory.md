# I. Free return and witnesses in finite-order arithmetic · [中文版](theory.zh-CN.md)

[Overview](README.md) · [Exact integer program](integer.py) · [II. The 208-state machine](machine.md)

**Theorem.** In ordinary set theory the function $B(h)=F(2,h,[])$ is total. If classical extensional arithmetic of all finite orders proves that a given unary numerical program is total, then $B(n)$ strictly exceeds its output on $n$ for all sufficiently large $n$.

Here and below a program can supply a checked trace as its witness. We prove the stronger witness formulation in Section 4. The argument uses the idea of interacting with a proof along a well-founded tree, inspired by [Adam P. Goucher's discussion of BMS](https://mathoverflow.net/questions/518288/is-the-order-type-of-the-bashicu-matrix-system-the-proof-theoretic-ordinal-of-z#518402). It includes its own termination and growth proofs.

## 1. Tables and calls

Use zero-based indices. A table $A$ consists of rows $(k,P,p)$ with level $k\in\mathbb N$, source table $P$ and map $p$ on its positions. Sources are finite nested data. Let $a_A(j)$ be the level at $j$. A position $j$ is **native** if its source has length $j$. Write $uA$ for replacing each $p$ by $u\circ p$, retaining its source and level. Juxtaposition or $+$ of tables denotes concatenation.

A state $S=(h,A)$ has two kinds of child.

* **Return.** Choose a row $(k,P,f)$ of $A$ and a native $i$ of $P$ with $f(i)=i$. Write $r=a_P(i)$. Define

$$
 u(x)=\begin{cases}
 x & x<i,\\
 j & x\ge i,\ f(j)=x,\ a_P(j)<r,\\
 |P|+x & \text{otherwise}.
 \end{cases}
$$

The child is $(k,P+uA)$. The chosen row itself also has a copy.

* **Growth.** If $h>0$, put $A_0=A$ and $A_{j+1}=A_j+[(h-1,A_j,\mathrm{id})]$. For every natural $j$ there is a child $(h-1,A_j)$.

For $F(m,h,A)$, start a counter at $m$. Visit all return children in the order of the rows and then of the selected positions, each in increasing order. Pass the current counter into the child and replace it by the result. If $h>0$, read the counter $b$ once at this point. Visit growth children $0,\ldots,b-1$ with the same counter convention. Finally add one and return. This is the first rule of [integer.py](integer.py).

### Position lemma

The following conditions define legal tables recursively.

1. Every source is legal. At position $j$ its length is at most $j$. At a native position the source is the exact preceding prefix and the map is the identity.
2. Each map $f:P\to A$ is an injection into positions preceding its row. It preserves levels and the entire source table of each position.
3. At a position $j$ of $P$ let the row be $(s,C,p)$ and at $f(j)$ in $A$ let it be $(s,C,q)$. Then $q(l)=f(p(l))$ for every $l$ in $C$ of level at most $s$.

These conditions hold at the empty root and are preserved by both operations. In fact, a map satisfying the last two preservation requirements carries the row's history on all levels through its own. Such maps compose.

To see the return case, $i$ is also native in $A$ since its source is preserved. The two prefixes below $i$ coincide. Applying condition 3 at $i$ shows that $f$ fixes every position below $i$ of level at most $r$. If $a_P(j)<r$ and $f(j)<i$, then $f$ fixes $f(j)$ by the common prefix and level preservation. Injectivity gives $f(j)=j$. Hence

$$
 M=\mathrm{id}_{[0,i)}\ \cup\ \{(j,f(j)):a_P(j)<r\}
$$

is a consistent partial injection from $P$ into $A$. On its image $u$ is the inverse of $M$, elsewhere it uses distinct suffix positions. In particular $u$ is injective and satisfies

$$
 u(x)=x\ (x<i),\qquad u(f(j))=j\ (a_P(j)<r),\qquad u(x)\le |P|+x. \tag{1}
$$

The map $u$ preserves the required history from $A$ to $P+uA$. In the common prefix each earlier reference stays fixed. At a lower-level position matched by $f$, all references tested in condition 3 have levels below $r$, so (1) undoes $f$ on each. At a fresh suffix position the claim follows from copying. Every copied row now points strictly earlier by the last inequality in (1). Since $|P|>0$, none of these copied rows is native. The old prefix remains intact. This proves the return case. Appending an identity row preserves all three conditions directly.

## 2. Termination without a bound on return height

Let $G(S)$ mean that the child relation just defined, restricted to legal states, is well founded below $S$. This predicate is defined before the following assignments. In particular return heights may be arbitrarily large compared with the current height.

An assignment $\alpha$ gives each position of level $r$ a set of pairs $(T,z)$ where $T$ is a state and $z$ assigns values at **all levels strictly below $r$** of its table. These domains exist by ordinary recursion on $r$. Write $\alpha_{<r}$ for restriction to those levels. Define

$$
 \operatorname{Tr}(T,\alpha)
 \quad\Longleftrightarrow\quad
 (T,\alpha_{<a_T(i)})\in\alpha(i)
 \quad\text{at every native }i.
$$

We use $T$ as a subscript also for its table. A row $(k,P,f)$ passes at $\alpha$ when

$$
 G((k,P))\ \land\ \operatorname{Tr}((k,P),f^*\alpha),\qquad
 (f^*\alpha)(j)=\alpha(f(j)).
$$

We prescribe a set for a native $i$ of level $r$, using only the levels and values before $i$. Include $(T,z)$ if $T$ has $i$ native at level $r$, the earlier levels agree, and the following condition holds.

> Consider every legal extension $D$ of $T$ of the same height by nonnative rows. An appended row may reference only positions below $i$, old positions of level below $r$, or appended positions. Consider every assignment $\eta$ on $D$ that agrees with the given prefix before $i$ and with $z$ at the lower old levels. If every appended row passes at $\eta$, require $G(D)$.

This includes the empty extension. The definition quantifies over arbitrary assignments and the already defined $G$. There is no recursion through the prescription itself. Call a state with assignment **correct** when its table is legal, all rows pass, and every native gets its prescribed set. Correctness does not depend on the current height.

Induct on the height $h$. First show $G$ for all correct states at this height, then $\operatorname{Tr}$ for all of them.

**First step, return.** For the selected row write $T=(k,P)$. Passing and $f(i)=i$ give $(T,(f^*\alpha)_{<r})\in\alpha(i)$. The position is native in the current table, so use its prescription. In $D=(k,P+uA)$ give the old positions in the domain of $M$ the values $\alpha(M(j))$, with arbitrary values at the remaining old positions. Give $|P|+x$ the value $\alpha(x)$. Then $\eta(u(x))=\alpha(x)$. Every copied row passes, since its pullback is unchanged. Its references have precisely the allowed scope. The prescription yields $G(D)$ at once.

**First step, growth.** At height zero there are no such children. Otherwise $(h-1,A_0)$ is correct. From correctness at $A_j$ the two lower-height assertions give $G$ and $\operatorname{Tr}$, making the new identity row pass. Give it its prescribed set. Old rows and earlier prescriptions are unchanged, so $A_{j+1}$ is correct. All growth children have $G$. Now every child has $G$, as required.

**Second step.** For a native $i$ use the state itself for $T$ and its lower values for $z$. In any extension from the prescription, replace the assignment on the old table by the original one. The allowed reads ensure that every appended row still passes. Earlier prescriptions and all original rows are intact and no new position is native. This is a correct state of the same height, so it has $G$ by the first step. This verifies the membership at $i$ and finishes the induction.

The empty table is correct at every height. Well-founded induction on calls now proves that $F$ terminates for every input at each reachable state. At one call the return list is finite and then only finitely many growth children are used. The same induction proves that $F$ strictly increases with its input at a fixed state and exceeds that input. Common children preserve strict increase, and any extra growth children only increase the counter further. In particular $B(h+1)>B(h)$ by the first growth child.

## 3. Reading resources off the call tree

Fix a prospective upper limit $q$ for the answer, a number $L$ of public positions and a public level bound $t$. A **world** $W=(h,A,x)$ has a legal well-founded state, $2\le x$, and

$$
                  F(x,h,A)<q .
$$

Its first $L$ positions must be native of levels at least $t$. Our budgets $x$ are lower bounds on the available input. Each return child is a world with budget $x$ if its source contains this public prefix. Each growth child of index $j<x$ is a world with budget $x$. We may also use the actual, possibly larger input to a child. These statements follow from monotonicity and the final increment. The state in a source row of an arbitrary world need not itself be a world. We only restore tables that were explicitly saved, or that come with such a witness.

The following estimates will be useful. At height 1 the result is at least $2x+1$. At height 2 there are at least $x$ growth children, each more than doubling, so the result exceeds $2^x$. At height at least 3, choosing growth index 1 therefore gives a new budget at least $2^x$, by following the first siblings at decreasing heights if necessary.

An **extension of rank $d$** from $W$ to $U$ is a map $f$ of positions into the new table which preserves levels, fixes positions below $d$ and carries each row $(k,P,p)$ to a row $(k,P,f\circ p)$ present in $U$. The budget cannot decrease. Positions of copied rows need not coincide with the images of the corresponding positions. Identity and composition work, and a rank $d$ extension is available at every smaller rank. The identity embeds a prefix in a larger table when the budget permits. The return map (1) extends the current world at rank $i$.

### Saving and restoring

Suppose $W_1$ contains the saved row $(h,W_0.A,\mathrm{id})$ with budget at least that of $W_0$. Use a public position $p<L$. After **any** rank $p+1$ extension $f:W_1\to U$, that row has become $(h,W_0.A,f)$ with $f(p)=p$. Take its return at $p$. The resulting world $Z$ has height $h$ and includes $W_0$ literally as a prefix. There is a rank $p$ extension $u:U\to Z$ with

$$
                   u(f(v))=v\qquad(a_{W_0}(v)<t). \tag{2}
$$

One growth step of index 1 makes just such a saved row at the new height. More generally, the growth tables of indices $j$ and $j+1$ at the same parent have this relation at the same lower height, with a common allowable budget. This allows one to save an entire finite sequence of contexts at once.

## 4. Language and interpretation

We prove the following witness bound. For a numerical relation $R$, if the finite-order calculus proves

$$
              \forall n\,\exists w\,R(n,w),
$$

then for all sufficiently large $n$ there is such a $w<B(n)$. For a provably total program use a numerical test for a complete halting computation with its output bounded by the code $w$. A pairing with the output plus one suffices. Such tests can be taken as defined arithmetic predicates. Equivalently one may use the numerical diagram below, which admits arbitrary tests on numbers, with no set variables as arguments.

### Proof rules

Use a classical tableau in which a finite list $\Gamma$ of assertions is to be refuted. The connectives are $\neg,\wedge,\exists$. Write $\forall y\,A$ for $\neg\exists y\,\neg A$ and $A\to C$ for $\neg(A\wedge\neg C)$. A biconditional is the conjunction of the two implications. The atomic formulas are numerical tests and membership. Type 0 is the numbers, type $k+1$ contains sets of type $k$ objects.

Use clash, weakening, cut, double negation, positive and negative conjunction, an existential with a fresh name and a negative existential instantiated by a name. A fresh name of any type can be introduced. On numbers allow any contradictory finite combination of numerical literals to close a branch, equal-number substitution, and the introduction of a number satisfying a numerical test whenever such a number is uniformly bounded by a fixed expression in existing numbers, zero, successor, maximum and $x\mapsto 2^x$. This includes the usual arithmetic operations by naming their values, as well as a truncated predecessor. The two other rules are as follows.

* For induction, suppose $\Gamma$ includes $\neg A(m)$. Close the base branch with $\Gamma,\neg A(0)$ and the fresh-number step branch with $\Gamma,A(i),\neg A(i+1)$. This closes $\Gamma$.
* For comprehension, adjoin a fresh $X$ with $\forall y\,(y\in X\leftrightarrow A(y))$, where $A$ may have parameters and arbitrary finite-type quantifiers. Closing this extended branch closes $\Gamma$.

These rules use only a finite part of the numerical diagram in any proof. Ordinary equality at positive types may be removed before applying them. For completeness, use numerical equality at type zero, ordinary membership $M_1$ for sets of numbers, and recursively put

$$
\begin{aligned}
 X\simeq_k X' &\iff \forall y\,\big(M_k(y,X)\leftrightarrow M_k(y,X')\big),\\
 M_{k+1}(X,Y) &\iff \exists X'\,(X'\simeq_k X\wedge X'\in Y).
\end{aligned}
$$

Each $\simeq_k$ is an equivalence. The next membership is invariant in the lower argument by transitivity and in the higher argument by definition of the next equivalence. Formula induction gives substitution. Apply ordinary comprehension to the translated body and read the resulting set through $M$: an equivalent witness gives the same body by substitution and the original argument itself witnesses the converse. This validates the extensional comprehension instances, including parameters. The translation commutes with the logical and induction rules and leaves numerical conclusions unchanged.

### Names and truth in a world

The following are sets in the metatheory. Numerical names are natural numbers, admissible at $W$ when at most its budget, unchanged by extensions. A type $k+1$ name is a triple $(X,p,V)$. Its moving position $X$ must have level $\ell=k+2$. The number $p$ is a fixed origin, and $V$ is a predicate of a world and an object of type $k$. Only $X$ moves under an extension. These domains are built by recursion on type. Worlds themselves contain no such predicates.

For $y\in(X,p,V)$ to hold at $W$ require a world $P$ with budget at most $W$'s, $p$ native of level $\ell$ in $P$, a row $(s,P.A,f)$ in $W$, and an admissible $z$ of type $k$ at $P$ such that

$$
                 f(p)=X,\qquad f_*z=y,\qquad V(P,z).
$$

Here $f_*$ is the action on names just described. This witness is carried by every extension, using the copied row. Only the actual positions of the name and its argument must be shared.

The rank of an atom is 0. Take the maximum for a conjunction, preserve rank for an existential and add 1 for a negation. Numerical tests use actual numerical values. Conjunction means both parts hold. An existential needs an admissible witness at the current world. The only modal clause is

$$
 W,e\Vdash\neg A
 \quad\Longleftrightarrow\quad
 \text{for every extension } f:W\to U
 \text{ of rank } \operatorname{rk}(A)+1,\quad
 U,f_*e\not\Vdash A .
$$

Here $e$ assigns the free names. By formula induction, satisfaction persists along any extension of at least the formula's rank. In the negative case compose extensions. Renaming names or substituting one for a free variable has the expected effect by the same induction. Atoms of higher type require only the witness row above. The quantification over future worlds always holds $q,L,t$ fixed.

## 5. A closed branch cannot be satisfied

For each finite refutation of $\Gamma$ there is a constant $c$ such that in every world with $L,t,h,x\ge c$ no admissible assignment satisfies $\Gamma$. The constant is independent of $q$. We prove this by induction on the refutation. At a rule increase the finitely many bounds of its premises to pay for the indicated fixed number of height decreases, to put all relevant ranks below $L$, and to put the levels of names in the rule strictly below $t$. All old names then obey (2). The induction rule below pays a variable number of rows in a single height decrease.

**Cut.** Suppose both $\Gamma,A$ and $\Gamma,\neg A$ are refuted. Starting with $\Gamma$, store the current world in a growth step of index 1. At the resulting world $\Gamma$ persists and $\neg A$ holds. Indeed, an extension of rank $\operatorname{rk}(A)+1$ with $A$ would return via the stored row at $p=\operatorname{rk}(A)$. At the restored height, $\Gamma$ holds by prefix inclusion and $A$ by the rank $p$ extension. Their parameters agree by (2), contradicting the first premise. The second premise now gives the contradiction at the world with the saved row.

**Logical and numerical rules.** Clash uses the identity extension. Weakening, splitting a conjunction and taking the witness of an existential are immediate. Double negation uses cut on $A$, closing the other branch by clash. Given $\neg(A\wedge C)$, cut on $A$ and then $C$. Both negative branches use the premises by weakening, and the two positive formulas already contradict the given negation. For a negative existential, cut on the specified instance. A positive instance gives the forbidden existential at once. These uses of cut add only finitely many steps.

The numerical diagram and substitution use ordinary arithmetic at the assignment. A fixed bound expression can be paid for by taking growth index 1 sufficiently many fixed times, keeping height at least 3 before each such step. Its new budget is at least $2^x$, which also covers a successor, and a maximum requires no extra step if both arguments are covered. Old truths persist by inclusion. For a fresh name of positive type, save a row at a sufficiently high height, descend by index 0 to $\ell+1$, and grow by index 1 to create a position of level $\ell$. Give it the empty predicate. Return by the saved row at a public position. The name travels by the return map and the old environment is restored. A fresh numerical name may be zero.

**Induction.** Let $m$ be the assigned number in $\neg A(m)$. Use growth index 1 to gain a budget $x'>m$. At the next growth take the worlds $W_0,\ldots,W_m$ of indices $0,\ldots,m$, all at one lower height and the common budget $x'$. Each includes the preceding table, with a row saving that table. All have $\Gamma$. We show that $W_i$ has $\neg A(m-i)$. At zero use persistence. For $i<m$, an extension from $W_{i+1}$ of rank $\operatorname{rk}(A)+1$ with $A(m-i-1)$ would return by the row saving $W_i$, at position $\operatorname{rk}(A)$. Now $\Gamma$ and $\neg A(m-i)$ hold from the prefix and $A(m-i-1)$ by transfer. This is the refuted step branch, at the same lower height. Thus the assertion holds at $i+1$. At $W_m$ the base branch closes. This proof spends two units of height even when $m$ is large.

### Comprehension, including later arguments

Let $A(y)$ be the body with the old assignment $e$ and $y$ of type $k$. Write $\ell=k+2$. Save the initial world with growth of index 1 at a height sufficient for the premise. Descend by growth of index 0 to height $\ell+1$, then take growth of index 2 to height $\ell$. The first new position $p$ is native of level $\ell$, beyond all public positions and all old parameters. Call the world after this first position $W_0$, using the common available budget. The second position saves $W_0$. At the world with both rows use the name

$$
          X=(p,p,V),\qquad
          V(P,z)\ \Longleftrightarrow\ P,(z,e)\Vdash A .
$$

The saved assignment $e$ here uses its literal earlier positions. We can require it to be admissible in $P$ as well. The body contains no $X$. The predicate is a subset of an already constructed domain, even for a body with higher quantifiers.

Put $M(y)=(y\in X)$. We must establish the formula
$$
 \neg\exists y\,\neg J(y),\qquad
 J(y)=\neg(M(y)\wedge\neg A(y))\wedge\neg(A(y)\wedge\neg M(y)).
$$

Suppose a future extension at the required rank has a witness $y$ and $\neg J(y)$. Use the second row to return at public position $\operatorname{rk}(\neg J)$. This restores $W_0$ as a prefix and transfers $\neg J$ with its argument. Denote the new argument again by $y$. By (2), $X$ is back at $p$, with the old parameters at $e$. The restored height is $\ell$.

Save this world with a growth of index 1. We will have $J(y)$ there, contradicting the transferred $\neg J(y)$. Each conjunct is a negation $\neg C$. If an extension of rank $\operatorname{rk}(C)+1$ has $C$, return by the last saved row at $\operatorname{rk}(C)$. This transfers $C$ and restores its parameters, including $y$. The height is now $\ell-1\ge1$.

* If $C=A(y)\wedge\neg M(y)$, take growth index 1. The newly saved row, with identity map, witnesses membership. Indeed $p$ was native, $y$ was admissible, and $A(y)$ gives $V$. This contradicts $\neg M(y)$.
* If $C=M(y)\wedge\neg A(y)$, use the membership witness $P,z,f$. We have $f(p)=p$ with $p$ native in $P$. Return at this **private** position. Every public position and all old parameters lie below $p$, so the return map fixes them. If $z$ is a number it is unchanged. Otherwise its level is $\ell-1<\ell$, so $u_*(f_*z)=z$ by (1), even if its position was allocated **after** $p$. Now $\neg A(z)$ transfers at its full rank and $A(z)$ holds by $V(P,z)$ and inclusion of the restored prefix $P$. This is impossible.

Thus the required comprehension formula holds. Return via the initial high saved row at a public position at least the rank of the formula. The new name travels to the resulting table, the old assignment agrees by (2), and the premise is available at sufficient height with all of $\Gamma$ and the comprehension formula. This proves the rule and completes the induction.

## 6. Extracting the bound

Let $q=B(n)$. Choose $L,t$ above the fixed proof bounds, and then $n$ sufficiently large. The root has two growth children. The first gives $F(2,n-1,[])>n$, since each positive height contributes at least one further call along the index 0 chain and the initial counter is 2. The second has that budget, height $n-1$, and one native row of level $n-1$. Take index 0 repeatedly down to height $t+1$, then growth of index $L$. The table now has at least $L$ native public positions of level at least $t$, including the initial row. All these descendant outputs are strictly below $q$. This gives the required world with budget greater than $n$.

Suppose there were no $w<q$ with $R(n,w)$. At every future world the budget is strictly below $q$ because $F$ exceeds its input. Thus $\neg\exists w\,R(n,w)$ holds here. The number $n$ is admissible, so $\exists n\,\neg\exists w\,R(n,w)$ holds, and persists at every extension of sufficient rank. Consequently the negation of the proved universal statement holds. Its refutation contradicts Section 5. This proves the strict witness bound and hence the theorem.
