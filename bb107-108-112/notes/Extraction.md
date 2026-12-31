# From a derivation of reflection to a ground list

[Notes](README.md) | [Conditional comparison](Transfer.md) | [Ground clauses](Ground-bridge.md)

This is an alternative way to estimate the fixed cost in the comparison. The paper argument below starts **given** a derivation of a fixed logical statement in a specified calculus. We do not have such a derivation with a certified size.

## 1. The fixed statement

Let $\mathcal A$ be the first-order Skolem presentation of the auxiliary structure in [the ground problem, §1](Ground-bridge.md#1-a-fixed-ground-problem). Take the universal closures of its displayed quantifier-free constraint templates, omitting the two query units $A(p,e)$ and $\neg B(e,w)$. All auxiliary formulas, including formulas inside predicate and constructor names, have explicit syntax. Use relational equality on the old sorts as in that presentation. Constructor outputs are raw names or witnesses, so no logical identity or congruence rule on the Skolem constructors is added. There is a ground constant in each sort. In particular give the successor of a number a named witness $\sigma(i)$ with the indicated graph clause. The predicate $B(e,w)$ tests whether the blank machine has halted by time $w$. The fixed predicate $A(p,e)$ checks a proposed ZFC + I1 proof of the designated halting sentence. These are primitive numerical relations, with the computation checks of the ground problem. No proof-verification unit is an axiom of $\mathcal A$.

The statement whose cost we need is

$$
 R\equiv\forall p\,\forall e\,(\neg A(p,e)\vee\exists w\,B(e,w)).
$$

For $\mathcal A$, take one-sided classical Gentzen sequents in negation normal form with finite sets as contexts, weakening, cut, and the usual introduction rules for $\wedge,\vee,\exists,\forall$. Both premises in the conjunction rule use the same context. The universal rule uses a fresh variable. Allow the displayed principal formula in the side context, hence retention at will. Variables may be renamed. Initial sequents are complementary literals with any context, and substitution instances of clausal axioms with any context. For a quantifier-free template take the propositional conjunctive normal form obtained by distribution. Every used clause carries the complete template and substitution as annotation. An axiom is instantiated by replacing all its free variables simultaneously. This is a standard calculus for a universal theory. Charge at least one per symbol, variable, constructor annotation, logical and term node and inference. A finite acyclic proof graph is also allowed if every displayed sequent is charged. Unfolding to a tree then preserves the height bound. No inference stands for an arbitrarily large unstated lemma.

## 2. Adding the two query clauses

Set $t_0=1$ and $t_{i+1}=2^{t_i}$. Assume for this calculation that a derivation of $R$ of cost at most $t_{140}$ is available. Introduce fresh constants $p_0,e_0$ and the query clauses $A(p_0,e_0)$ and $\neg B(e_0,w)$ with arbitrary term $w$. Generalize on a fresh variable in the second, form the conjunction with the first and introduce the two existential witnesses in $\neg R$. Cut against the supplied derivation. This adds a fixed number of inferences in a fixed alphabet. The code of an actual program or its proof never occurs in this syntax. With the formulas written out and this fixed addition charged, the refutation must fit the following allowance.

## 3. Extracting the ground instances

Suppose a proof from the clausal axioms closes the empty sequent with length $\ell\le t_{141}$. Additional query clauses with fresh constants are allowed. There exists a propositionally inconsistent list of ground template instances whose fully annotated size $b$ satisfies

$$
                         b<t_{t_{150}} .
$$

The bound on $\ell$ has one extra tower level for attaching the query at the root.

Keep cuts on literals. Define the rank of a compound formula as one plus the largest immediate rank, and give literals rank zero. Rename eigenvariables above every substitution to avoid capture. Suppose two derivations of $\Gamma,A$ and $\Delta,\neg A$ have cut ranks strictly below $d=\operatorname{rank}(A)>0$. The cut can be reduced to those lower ranks. To recall the height and depth costs, let $h_1,h_2$ be the derivation heights counting a leaf as 1. Proceed by induction on $h_1+h_2$.

* If a side context already contains one of the cut formulas in the needed position, use the corresponding premise, weakened. A clausal or literal initial sequent survives deletion of the compound cut occurrence. Otherwise commute a nonprincipal last inference over the cut by applying the induction to each of its premises. If that inference is a cut, it already has smaller rank.
* When both last inferences are principal, remove any retained occurrences from their premises by induction against the whole other derivation. This uses a strictly smaller height sum. If an occurrence was absent, just weaken its premise. The resulting contexts are included in $\Gamma,\Delta$ apart from the immediate subformulas. For a conjunction and the opposite disjunction use two lower-rank cuts on those subformulas. For a universal and the opposite existential substitute the latter's term for the fresh eigenvariable of the first reduced premise and use one lower-rank cut. All weakenings may be carried through existing derivations by enlarging contexts.

With $h=h_1+h_2$ the resulting height is at most $3h$. If term depths in the two inputs were bounded by $D\ge1$, the resulting depths are at most $2^h(D+1)$. This follows from the same induction, since the only new term construction is one substitution after the smaller reductions. Renaming and weakening do not increase depth. The propagation to each axiom annotation is the same substitution on each displayed argument.

To remove all cuts at one largest rank, work from leaves to root. If both initial height and term depth are at most $M\ge10$, a subtree of old height $j$ has new height at most $8^j$. Its new term depth is at most

$$
            (M+1)\,2^{\,\sum_{i\le j} (2\cdot8^i+2)} .
$$

Indeed the reduction of one cut multiplies the previous bound, with a one-unit margin, by at most $2^{2\cdot8^j+1}$. Both outputs are less than $t_4(M)$ with $t_0(M)=M$ and $t_{i+1}(M)=2^{t_i(M)}$. At most $\ell$ ranks must be removed. With $L=t_{141}$ all sizes in this pair of measures are therefore bounded by

$$
                   M_\ast=t_{4L+142}.
$$

Because the final sequent is empty and all remaining cuts are atomic, no compound formula can occur in the resulting tree. This follows directly from the root upwards. Replace every remaining free variable by a designated constant of its sort. The tree now uses only propositional axioms, weakening and literal cuts. The initial template instances must be inconsistent as a finite propositional set. Forget the unused contexts and retain one full instantiated template for each axiom leaf. This may only strengthen the clauses used by that leaf.

There are at most $2^{M_\ast}$ leaves. The arity of each term constructor and the size of its annotation are at most $L$ before substitution. The tree of a substituted ground term has at most $(L+1)^{M_\ast+1}$ nodes, each with at most $L$ annotation symbols. Multiplying by another factor $(L+1)^3$ for displayed argument lists, labels and rule annotations is sufficient. This gives $b<t_{4L+148}<t_{t_{150}}$. A propositional truth table is unnecessary for the contradiction. If it is included, the additional exponential still fits.

## 4. Plugging the size into the comparison

For a list of the above size take $U=\max(t_{100},2^{(b+1000)^4})$. In the notation of the [transfer calculation](Transfer.md), $T_{18}(U)<t_{t_{155}}$. Indeed $b<t_{t_{150}}$ leaves ample room for the polynomial, one exponentiation, and 18 further exponentiations before tower height $t_{155}$. Thus a derivation as in section 2 and a successful stream through an unsaturated $c_E$ with $E>t_{t_{155}}$ would suffice for the numerical part of the conditional comparison. The proof of the finite valuation and its interpretation are separate inputs. A qualitative proof of the existence of some finite refutation does not give the required size estimate.
