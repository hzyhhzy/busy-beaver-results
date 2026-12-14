# III. A bound at a specified FGH input · [中文版](hierarchy.zh-CN.md)

[Overview](README.md) · [I. Termination and witnesses](theory.md) · [II. The machine](machine.md)

Write $H(0)=1$, $H(x+1)=2^{H(x)}$ and $B(h)=F(2,h,[])$ in the notation of Part I. In this part a **subscript** on $F$ denotes the fast-growing hierarchy. We will prove

$$
 \Lambda=\mathrm{PTO}(Z_\omega),\qquad
 B(H(n))>H(F_\Lambda(n))\quad(n\ge255).
 \tag{1}
$$

This gives an explicit argument for the machine. Eventual domination alone would leave the threshold open.

## 1. The order and its fundamental sequences

Take the full tree of finite call paths, keeping the indices even if two children have identical data. Return children come first in execution order, followed at positive height by all growth children in order $0,1,\ldots$. A proper extension precedes its prefix. Otherwise compare the first differing child indices. For a node $X$ write $L_X+1$ for the order type of its subtree including itself. By Part I the tree has no infinite path. The order is a well-order. Indeed, in an infinite descending chain the first child index must eventually stabilize after the root is discarded. Repeating in that subtree gives a path.

The first subtree at $R_{h+1}=(h+1,[])$ is exactly the tree at $R_h$. Identify it with this initial segment and put

$$
 L_X=\sum_{Y\text{ child of }X}(L_Y+1),\qquad
 \Lambda=\sup_h(L_{R_h}+1).
$$

Thus every cut below $\Lambda$ is represented by the node immediately after it. At a limit cut this node has infinitely many children. Let $J(X,n)$ list all its returns followed by its first $n$ growth children. At a node without growth use just the returns. If the subtree starts at $\beta$, use

$$
 (\beta+L_X)[n]=\beta+\sum_{Y\in J(X,n)}(L_Y+1)
 \quad\text{at limits},\qquad
 \Lambda[n]=L_{R_n}+1 .
$$

The sums use list order with multiplicities. These are increasing cofinal sequences, compatible with the initial-segment identifications. Set

$$
 F_0(n)=n+1,\qquad F_{\alpha+1}(n)=F_\alpha^{[n]}(n),
 \qquad F_\lambda(n)=F_{\lambda[n]}(n)\quad(\lambda\text{ limit}).
$$

Brackets in a superscript count iterations. We only need $n\ge2$, where every function increases its argument strictly.

## 2. Identifying the ordinal

Use the supremum of the types of primitive recursive well-orders provably well-ordered in $Z_\omega$, with the nonempty-subset formulation of well-order. One can use recursive presentations with provably total tests as well.

**Upper bound.** Fix $h$. Restrict heights to at most $h$ and all row levels, recursively, to less than $h$. All children stay within these bounds. Maps are finite vectors on their domains. Finite paths and their order are primitive recursive. For each fixed $h$, Section 2 of Part I works in a finite order of arithmetic. Here are details of the coding, also used in Section 4 below.

* The induction works for **any progressive predicate** $G$ on bounded legal states. The only inference about $G$ is from all immediate children to the parent. For path well-foundedness take $G(X)$ to say there is no infinite path starting at $X$.
* At each $r<h$ use one relation $A_r(j,T,Z_0,\ldots,Z_{r-1})$ for the slices of level $r$. The first two arguments are numbers, and $Z_s$ has the same type as $A_s$. Write false outside the intended positions. The lower assignment in a test at $T$ is restricted to positions of $T$ at the indicated levels. Restriction, pullback, override and the addition of a single prescribed slice are comprehensions. In the prescription, quantify over all $h$ components of the possible new assignment. The prescription uses $G$ and the passing tests, never the assertion that the new assignment is itself prescribed.
* The two steps at each height are repeated $h+1$ times. The growth argument at a positive height uses ordinary number induction on the number of appended rows. Existence of an assignment for each finite table in this induction suffices. There is no choice of a sequence of higher-type witnesses.

Finite tuples of lower types are convenient here. They are available in the usual pure finite types by lifting lower types by singleton, using tagged disjoint copies for the coordinates and taking their union in a set one type higher. At level zero use number pairing. More explicitly, injections of finitely many copies into a pure type are given on numbers by pairing and on sets by coding the members with one fixed tag and adjoining a separate marker carrying the copy index. The marker also distinguishes empty sets. Substitution uses extensional equality. All these operations require only finitely many types for fixed $h$.

A descending chain of paths would give an infinite path by the stabilization argument, using number comprehension and least indices. Equivalently, from a nonempty subset without a least path one recursively chooses a smaller member by least numerical code. Thus $L_{R_h}+1\le\mathrm{PTO}(Z_\omega)$ for every $h$.

**Lower bound.** We give the ordinal version of the witness argument to avoid inferring an order type from a growth rate. Let $\rho(X)=\sup_{Y\text{ child of }X}(\rho(Y)+1)$, so $\rho(X)\le L_X$. Suppose a primitive recursive order of type $\delta$ on a numerical domain $D$ has a proof of well-order. Entailment of a least element refutes the following pair of assertions about a set $E$ of numbers, with $a\prec b$ including the domain checks.

$$
 \exists a\,(a\in E\land D(a)),\qquad
 \neg\exists a\,\big((a\in E\land D(a))\land
       \neg\exists b\,(b\in E\land b\prec a)\big).
 \tag{2}
$$

Apply Sections 4–5 of Part I with these changes.

1. All numbers are admissible. Replace the numerical budget by an ordinal $b_W\ge\rho(W)$, weakly **decreasing** under extensions. In a membership certificate require $b_P\ge b_W$ for its saved prefix $P$. Allow all growth indices. At a family of growth siblings keep the parent's budget for every sibling. At a return one can take the new state's rank, which is strictly smaller than the old state's rank and hence smaller than the old budget. All saved prefixes used in a restore therefore extend to the result.
2. Allow one extra fixed name $E$ at type 1, carried unchanged, with
   $a\in E$ true just when $a\in D$ and $\operatorname{rank}_D(a)\ge b_W$. This persists. Ordinary names introduced by comprehension are still interpreted by the row clause. The fixed name is unchanged in every transport or inverse transport, including when used as an argument of a higher type.
3. The proof of the refutation bound now needs only $L,t,h$ large enough. Numerical witnesses are free. The induction row family may be taken at any finite length. Cut and comprehension still take exactly the saves and returns of Part I. The membership-to-body direction uses the saved budget inequality in item 1. These are all the budget uses in that proof.

Take $h$ above the proof bounds and suppose $\delta\ge\rho(R_h)$. Use growth indices $L$ and $L+1$ of $R_h$, with $L\ge2$ sufficiently large and $h-1\ge t$. In the latter state $W$ set $b_W=\rho(W)<\delta$. The first formula of (2) holds by taking an element of rank $b_W$. The last row saves the preceding sibling's table with its public prefix. At any extension $U$ of rank 2, this row still permits a return at public position 1. The return gives $Z$ by an extension of rank 1 with

$$
 b_Z=\rho(Z)<\rho(U)\le b_U .
$$

Thus for any proposed minimal $a\in E$ at $U$, the element of rank $b_Z$ belongs to $E$ at $Z$ and precedes $a$. This contradicts the inner negation in (2) at $U$. Hence both formulas hold at $W$, impossible. This proves $\delta<\rho(R_h)$ for sufficiently large $h$ and gives the first equality of (1).

## 3. A finite proof that forces the FGH evaluation

For a list $A$ of nodes define functions $f_A$ by
$f_{[]}(m)=m+1$ and

$$
 f_{AX}(m)=v_{A,X}^{[m]}(m),\qquad
 v_{A,X}(y)=f_{A+J(X,y)}(y).
$$

Here $AX$ appends $X$. Each subtree transforms an incoming function into an outgoing function. This is a well-founded recursion on subtrees, processing the child list from left to right. When $A$ covers the cut $\beta$ before $X$, the child list implements the cut at $\beta+L_X$, taking its fundamental sequence at $y$ if it is a limit. The root then implements one successor. In particular $f_{[R_n]}(n)=F_\Lambda(n)$.

Use a number $m$ and a stack with its top at the left. The three transitions are

| Before | After |
| --- | --- |
| $m,\ U([])::S$ | $m+1,\ S$ |
| $m,\ U(AX)::S$ | $m,\ V(A,X)^m::S$ |
| $m,\ V(A,X)::S$ | $m,\ U(A+J(X,m))::S$ |

The power puts $m$ copies on the stack. Each $V$ reads the **current** number. By subtree induction, if $U(A)$ implements $f_A$ on every tail stack, then $U(AX)$ implements $f_{AX}$ on every tail. Indeed the child list is finite at each input, and one then iterates the $V$ task. Consequently the unique empty-stack value reached from $n,[U([R_n])]$ is $F_\Lambda(n)$.

Let $E(m,S)$ be the numerical test for being on this trace. Only the initial fact and the three one-step implications are used. They are true entries of the numerical diagram in Part I. In particular using this predicate does not give a rule for **finding** an empty-stack witness. One may equally take existence of a finite coded trace up to that configuration. Define

$$
 Q(S)=\neg\exists m\,E(m,S),\qquad
 P(A)=\forall S\,(Q(S)\to Q(U(A)::S)),\qquad
 G(X)=\forall A\,(P(A)\to P(AX)).
$$

Quantify over valid codes, restricting the lists to the bounded legal states of Section 2. With the first transition, $P([])$ holds. Suppose $G$ holds at every child of $X$ and assume $P(A)$. Number induction along the list gives $P(A+J(X,m))$ for each $m$. Hence $Q(S)$ implies $Q(V(A,X)::S)$ by the third transition. Number induction gives the same implication for $k$ copies of $V$. Using $k=m$ and the second transition proves $P(AX)$. Thus $G$ is progressive. Applying Section 2 with $h=n$ gives $G(R_n)$. It follows that $Q([])$ contradicts the initial fact. This derivation uses no actual evaluations of the hierarchy.

## 4. An explicit allowance for this derivation

We detail the size allowance because a statement with an unspecified threshold cannot be used at the input 255. The allowance below greatly overpays for the proof. Put $e_0(x)=x$, $e_{i+1}(x)=2^{e_i(x)}$ and

$$
 d=(n+10000)^{1000},\qquad C(n)=e_{64}(d).
$$

The refutation of $Q([])$ just given works in the numerical worlds of Part I with $L,t,h,x\ge C(n)$. We spell out how to count it. There are two independent costs, the number of nested inferences and the budget needed to **name** a number in one inference.

**Numerical names.** Use fully written bracket strings with one leading bit, fixed 8-bit letters and unary numerical leaves. A map lists its values on its source. If the old numbers are bounded by $x\ge n+10000$, all decoded lengths and leaves are at most $x$. We can name one of the following at a time.

* Projection, restriction, prefix, length, change of index, a map value or inverse image, a tuple, or a splice is bounded in string length by $(x+2)^{10}$. A return copies at most $x$ rows, preserving each entire source and replacing only its outer vector. A changed index is at most $2x$. These operations fit the same bound.
* A batch of $j\le x$ identity rows stores the preceding string and a vector at each step. If the current length is $s$, the next length is at most $4s+100(x+2)^3$, since the number of positions is at most $2x$. This gives length below $e_2(x)$ even with full duplication.
* There are at most $x^2$ returns and $x$ growth entries in a child list. Task construction, appending the list, copying a task $m\le x$ times, and forming the initial configuration thus all fit below $e_3(x)$ in length. The numerical codes fit below $e_5(x)$. Invalid inputs can return zero.

Use a fresh numerical name for each intermediate code. The tests for its defining graph, legality and the three transitions can be atomic. The diagram rule closes inconsistent literals on the names. It never introduces a number on account of mere existence of an unbounded search result. Five growth steps of index 1 suffice for each operation, by Part I, Section 3.

**Logical names.** For the size estimate it is convenient to allow relation types with finite lists of lower arguments, as in Section 2. This is a direct variant of Part I. A name of order $r>0$ has level $r+1$. In the membership clause take a tuple of admissible arguments at the same saved world, transport them coordinatewise and require the predicate on the tuple. Comprehension has a single simultaneous universal block, expressed as $\neg\exists\vec y\,\neg J$. The private return recovers every positive argument since each has level strictly less than the new name's level. The other rules and the cost per save are unchanged. For extensional reasoning translate each membership by existentially choosing equivalent representatives of its positive arguments, just as in Section 4 of Part I. At type zero use numerical equality. Thus no numerical coding of a higher-type object is charged.

**Counting finite proof instructions.** Here are reproducible upper bounds for expanding the proof schemes. Keep cuts on the intermediate claims, including the two claims per height in Part I, Section 2. In particular one never substitutes the proof of progressiveness for each use of progressiveness, nor a proof at height $i$ into each use at height $i+1$.

| Scheme | Indices that have to be written out | Indices handled by quantifiers or induction |
| --- | --- | --- |
| Legality, maps, scope and numerical facts | none | table positions, row lengths, codes |
| Restriction, pullback, override, pass, prescription | output slice, tested slice, lower argument | positions and states |
| Correctness, trace and preservation under equal slices | native level, tested level, lower argument | positions, rows and assignments |
| Return, growth, verification of the prescription | height, gate level, tested slice, lower argument | rows, growth index and extension |
| The proof with $P,Q,G$ | three transitions | stack, number of copies and child index |

Here are more details on using this count.

1. Write a slice equality as universal pointwise equivalence and a tuple equality as the conjunction of its slice equalities. For a row test, pull back the lower slices by one comprehension each and then test membership. In a prescription compare the proposed assignment with the prescribed prefix and lower slices this way. In the return argument split a position into prefix, old lower, other old, and suffix. For override split it into old and new, and use the three allowed reads of an appended row. For growth split into old and last. In each case equality of the two tests is just substitution of the coordinate equalities in membership. Arithmetic side conditions are diagram clauses. These instructions also prove that equal restrictions give equal prescriptions by taking an arbitrary extension and the same assignment on both sides.
2. For clarity, a coarse way to bound the written schemes before expanding names is to allow $10^4$ symbols or elementary inferences per block at fixed indices. A block introduces the indicated objects, takes the above position cases, reads a coordinate, uses a defining equivalence or substitutes equals, and generalizes. There are at most four position cases with at most three allowed reads, two directions of equivalence and the two halves of passing. Each such case uses fewer than 100 instructions (introduce the test arguments, take the indicated defining clauses, replace the arguments one at a time, use the clause in reverse and discharge the assumptions). Lists of arguments, clauses, induction hypotheses and coordinates are counted separately by their indices. There are fewer than 100 such blocks before indexing, counting the two sides of each operation and the base and step of each induction separately. Allow even 20 independent indices in $0,\ldots,n+1$ instead of the four in the table, and a further factor $(n+10000)^{20}$ for argument and variable lists. This fits in $d$. All position loops of unknown length in the table are single quantified proofs or number inductions. Numerical predicates here refer only to the numerical data, never to truth of an assignment.
3. Even if definitions in this list are copied literally, a dependency chain has length at most $d$ and each expansion has at most $d$ children. The expanded size is below $e_2(d)$. For extensionality, at each type write out the equivalence laws, invariance of membership and substitution through the formula by induction on its syntax. The former laws use only the corresponding lower-type laws and the two directions of the defining equivalence. For substitution through a connective or quantifier take one copy for each immediate subformula in each direction. For comprehension apply this substitution to the body after choosing the equivalent tuple, and use the tuple itself for the reverse implication. Thus even $s^2$ copies of size $s^2$ per level, with $s=e_2(d)$ and depth $s^2$, give less than $e_5(d)$ instructions including formula lengths. These are ordinary proofs with cuts. Each inference in the resulting classical proof can be read as a refutation by cutting on its conclusion and decomposing its principal formula. Even allowing a full binary decomposition to the length of the proof at every inference, the refutation has size below $e_9(d)$.
4. In the refutation bound of Part I, take $L$ above all ranks and $t$ above all name levels. A rule needs at most the maximum premise height plus 20, with a floor of $t+10$. Indeed each auxiliary cut uses one save, induction uses two decreases, and the low excursion of comprehension restores the high saved row, costing only its first decrease at the premise. A numerical naming step uses at most five. A repeated list of names is counted as separate instructions. The initial numerical budget need only cover the fixed input and constants, since new numerical names are paid for at use. All these bounds are below $C(n)$.

## 5. Keeping the next input large enough

For $n\ge255$ put $r=H(n)-1$ and $q=B(r)$. We have $r>C(n)+10$. For example $H(n-65)>d+10$, since $H(k)\ge 2^{2^{k-2}}$ for $k\ge3$ and $2^{n-67}>1000\log_2(n+10000)+1$. Apply another 64 exponentials.

Initialize a world as in Part I, Section 6 with $L=t=C(n)$ and root height $r$. The first growth child gives budget greater than $r$, the second supplies that budget at height $r-1$, and growth to height $t$ supplies the public rows. If the empty-stack value were at least $q$, every world with this cutoff would satisfy $Q([])$, since its numerical names are below $q$. Section 4 refutes this. Therefore $B(r)>F_\Lambda(n)$.

At height at least 3 a call with input $x\ge2$ exceeds $H(x)$. It has at least $x$ growth children, each exceeding $2^y$ at its current input $y$ by Part I. In the computation of $B(r+1)$ the second growth child has height $r$ and input $B(r)$. This proves the second inequality in (1).

Finally $B$ is increasing, $2^{2048}>255$, and $F_\Lambda$ strictly increases its argument. Starting with Part II and iterating (1) gives

$$
\begin{aligned}
 BB(208)&> B^{[255]}(H(2^{2048}))\\
        &> H(F_\Lambda^{[255]}(255))\\
        &> F_{\mathrm{PTO}(Z_\omega)+1}(255).
\end{aligned}
$$

The first of the machine's 256 rounds supplies the initial tower. Each of the remaining 255 rounds restores a tower above the next hierarchy value.
