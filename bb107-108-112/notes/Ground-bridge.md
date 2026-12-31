# A reduction to proof length for one fixed logical lemma

> [Status and dependencies](README.md) · The reduction below is conditional on the cited interpretation and the available finite stream. The uniform I1 estimate is open.

[Input and resource calculation](Finite-interface.md) · [Transfer](Transfer.md) · [Underlying one-row interpretation](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md)

The fixed problem uses only two opaque number names, one for a proof and one for its program. Its clauses are independent of the size of either code. The question is whether a single finite list of these clauses already gives a contradiction within the resources of one successful stream.

Use $t_0=1$, $t_{i+1}=2^{t_i}$ and $T=\mathsf{ZFC}+I1$. As in the [finite interface](Finite-interface.md), $E$ is an index with $c_E<m$ and success of the one-row stream at all inputs through $c_E$.

## 1. A fixed ground problem

Let $A(p,e)$ and $B(e,w)$ be the numerical predicates of [the finite interface](Finite-interface.md#1-codes-atoms-and-the-two-conclusions). Use two *uninterpreted* bottom constants $p,e$. No bound, numeral names or machine-specific premise is written into this problem.

Use the following recursive list $\mathcal G$ of ground propositional constraints. The sorts are numbers, cells, sequences, ordinary labels and tables. Use separate copies for the sorts, so a numeral can be a label through $\beta$. Take free constructor terms, without identifying distinct spellings. In the following descriptions take every well-sorted ground instance, retaining quantifier-free Boolean connectives as propositional connectives.

* Use zero through twelve, the bottom cell, four low and thirteen high cells, their two finite sequences, and the designated record table $\mathcal Z$ as initial constants, with their specified order, indices and entries. Include $A(p,e)$ and every $\neg B(e,w)$.
* For every formula $\varphi$ of the auxiliary language of Cao 09 §§11.2 and 15.2 and tuple of terms of its sorts use a proposition $S_\varphi(\vec t)$. For atomic $\varphi$ identify this with the atomic proposition. The auxiliary language includes the **fixed finite** numerical predicates for coding, $A,B$, and bounded verification of the relevant computation records. For the fixed language one only needs the finitely many bounded subformulas of these verifiers. General label equality abbreviates the ordinary formula Eq of Cao §15.2. No equality is required on tables.
* Include the Tarski clauses for negation and conjunction. For $\theta=\exists x\,\varphi$ use both

  $$
   S_\varphi(\vec t,u)\Rightarrow S_\theta(\vec t),\qquad
   S_\theta(\vec t)\Rightarrow S_\varphi(\vec t,w_\theta(\vec t)).
  $$

  The new constructor is a witness choice. All constructor terms are treated as parameters in $S$, with **no constructor added to the quantified auxiliary language**.
* Give each label a cell, each bottom number a bottom label, each bottom label its number, each sequence its last index and its entry at every legal index, each table its ordinary entry at any number, and each pair of cells a common strict upper bound. Use constructors, the corresponding graph atoms, their functionality where required, and the atomic comparison laws. Cells have a strict transitive order above the least cell, with equality, without requiring every two arbitrary cells to be comparable. Sequence equality means agreement of indices and entries. One can for two unequal sequences with equal last index use a constructor giving a distinguishing index below or at that bound. Entry tests for a table are exactly the ordinary tests of its entry. Use the bottom-label and cell assignment rules and the constant readings outside the domain of $R$. Require the usual equality congruences of numerical, sequence and cell atoms. The symbol Eq on labels can be expanded before these clauses are used.
* Use the ordinary graph axioms for arithmetic on the natural numbers, with total successors, predecessors at positive numbers, functional partial graphs of $+,\cdot,\exp$, and their recursion equations wherever the indicated outputs are named. More explicitly, include base values, and from an old evaluation and a named evaluation of the right side of a recursion step infer the corresponding new graph value. Use the elementary comparisons, discreteness, minimality of zero and linear order. For each fixed bounded verifier include its truth clauses on named arguments. At a bounded existential with named bound, a positive decision supplies a witness below that bound by a constructor. At a primitive recursive atom include the implication from each named accepting or rejecting computation certificate to the appropriate sign. This is a **syntactic list of the fixed programs and their defining checks**, with no scheme asking if an arbitrary supplied program is correct.
* For any auxiliary $F(i,\vec x)$ introduce a Boolean $J_F(\vec t)$ for the step claim, with two number constructors $u,v$ on the same parameters giving a failing pair if $J_F$ is false. Include the implications

  $$
  \begin{aligned}
   J_F\land\operatorname{Succ}(i,j)\land S_F(i,\vec t)&\Rightarrow S_F(j,\vec t),\\
   \neg J_F&\Rightarrow\operatorname{Succ}(u,v)\land S_F(u,\vec t)\land\neg S_F(v,\vec t),\\
   S_F(0,\vec t)\land J_F&\Rightarrow S_F(n,\vec t).
  \end{aligned}
  $$

* For each valid row code $i$ have constructors $h_i$ on all the sorts. Include preservation and reflection of each auxiliary formula on an entire tuple, fixation of numbers, the marked-cell shifts and cutoff fixations, and the graph and composition equations on labels and cells, exactly as in [the stream argument §§5–8](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md#5-marked-cells-and-synchronizing-rows). Guard every row specification by the numerical coding relation which permits it. In particular use (14) as a **two-step composition**, and both lines of (16) with the stated cutoffs. Equal code numbers give the same image on the old sorts modulo their respective equalities. Tables need no image uniqueness. For the fixed generator of the stream these are finite templates.
* For any auxiliary formula $\varphi$ use a constructor $Z_\varphi(\vec t,d,c)$ for comprehension when $d,h_\ast d<c$. It is in cell $c$ and for every pair of labels

  $$
   R(Z_\varphi,x,y)\ \longleftrightarrow\
   \operatorname{cell}(x)\le d\ \land\ y<c\ \land\
      S_\varphi(\vec t,h_\ast x,y).
  $$

  Again $h_\ast x$ occupies a parameter place.

Guard partial constructors by their domains and leave their values unrestricted outside the domains. Constructors do not have to be congruent as terms. When quotienting, the clauses for the *relations* give the required well-definedness. For the row functions this follows from equivalence of codes, preservation of Eq and the corresponding laws for the other old sorts.

For concreteness a certificate is a finite list of instantiated constraints, accompanied by their template names, parameter lists, explicit formula trees, substitutions and **expanded ground terms**, together with a truth table checking that no propositional valuation satisfies the list. In particular an address for a formula never stands in for its missing syntax. A conventional arithmetic verifier can check the entire certificate by finite loops. All scratch strings and computations can instead be included as a bounded verification trace. Let $b$ count all written nodes of the expanded list, including guards, terms, tuples and formula annotations.

## 2. Cost of *any* such certificate, with no search bound

Suppose $A(p,e)$ holds on actual numbers below $t_{12}$ and $B(e,w)$ fails for every actual $w<m$. Consider any list of size $b$. Let

$$
 u=2^{(b+1000)^4},\qquad
 U=\max(t_{100},u),\qquad t_0(U)=U,\quad t_{j+1}(U)=2^{t_j(U)} .
$$

Assume $E>t_{120}$ and $t_{18}(U)<E$. In using the finite interface below we need the stream through index $t_{10}(U)$, which this condition supplies. All quantitative arguments in [the finite interface](Finite-interface.md) apply replacing $t_{100+j}$ for $j\ge0$ by $t_j(U)$ and retaining the lower small numeral bounds. In particular the stage $s=t_5(U)$ and the input $c_{t_{10}(U)}$ suffice. There are $U$ requests, and final comparison reserve $A_0=2^{100U+1000}$.

Here is why the list has a satisfying valuation. Traverse terms in order of subterm occurrence, remembering names already assigned. At guarded constructors settle the guards first. Inactive constructors get an arbitrary existing name in the sort. For a witness constructor decide the sign of its existential and, if positive, decide the exclusion command for its body with the full admissibility test. The signed existential rejects that command, so a new name with positive body is obtained. A command decision for $J_F$ uses the exclusion in Cao (10) and provides both numbers at once if refuted. If the command is retained, its use for induction costs the short edges within one column, independently of $n$. For the remaining constructors use the actual entries, pairings and comprehension records of the finite interface. For successors and strict upper bounds decide the exclusion command. Cao §17 rules out retaining it within two edges. In-range bounded witnesses and distinguishing indices are present at the current stage. The order of requests never requires evaluation of a constructor on an argument still undefined. For example, the sign of the existential whose witness is being constructed uses only its old parameters.

Decide each required formula sign by the two empty-binding decisions on its positive and negative tests. Exactly one sign survives by complementarity and the identity arrow. Use the following extra decisions for propositional clauses containing logical operations. For a positive conjunction decide the exclusion of the two positive tests. It cannot be retained. For the negative conjunction or a negative existential the corresponding already named positive premises imply rejection of their opposite signs by compression, contradicting the negative command. For a positive existential the witness clause has already been treated. These are the same local arguments as (5) and (7a) in Cao. There is no need to instantiate an entire quantified sublanguage at once.

Equalities and identity of table readings use actual data, with two further columns available for Eq and for row compositions. Opposite signs on paired tuples, failures of the graph equations, and failures of the comprehension equivalence are impossible by the record comparison and equation arguments in Cao §§17, 21. A guarded graph evaluation involving a fixed computation predicate is correct at the named numbers by actual verification. Every use of $\neg B(e,w)$ is justified by $w<m$. These checks are simultaneous because previous commitments persist.

To bound work, for each written occurrence one may name its tuple of at most $b$ arguments and request the two signs of every displayed subformula, also on its paired tuple and the two tuples used to compare a record. Even treating each of the at most $b$ instantiated clauses as having $b$ subterms, $b$ formula occurrences, $b$ intermediate subformulas, and $b$ guards, $10^5(b+1)^8$ requests suffice. Exclusion of a pair of labels only requires a pair of bounded extra requests, without repetition by the size of their values. The ranks are bounded by $20(b+1)+1000$, since the quantified auxiliary formulas are written out. These bounds fit in $U$ with the reserved margins. Thus **no certificate with $t_{18}(U)<E$ exists** in this situation.

## 3. The fixed countable-model lemma

Here we use the same paper inputs for interpretation and choice recovery as in the one-row theorem. The following lemma has **no table order, machine, numeral for the input proof, or pilot count as a parameter**.

**Lemma.** No Boolean assignment satisfies every constraint of $\mathcal G$.

Indeed a satisfying assignment would give the countable auxiliary structure on the terms, with the truth of any fixed formula given by its $S$-assignment. The Tarski clauses prove this by induction on formulas with a free tuple of terms. First one can use the raw term domains. On old sorts pass to the indicated equivalences. The definitions of Eq and of entries make all primitive atoms invariant. In particular the value read from a table is the value of an ordinary entry. Thus the truth translation also passes to the quotients. No new quantified formula contains a row map. The countable structure may have nonstandard numbers.

The step clauses give induction with arbitrary auxiliary parameters. The arithmetic graphs are total by the defining recursions and that induction. The bounded truth clauses agree with the resulting arithmetic. Internal primitive recursive computations always have certificates in this arithmetic, so the fixed graph predicates agree as well. Apply Cao 09 §§18.2–21.1, followed by [stream interpretation §§7–9](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md#7-output-of-the-label-and-quotient-arguments), to this structure. These steps use the elementary shifts, comprehension, table graphs and transported table graphs specified in §1. They give a model of $\mathsf{ZF}+\operatorname{Tr}(D,1)$ whose natural numbers are exactly the bottom numbers with the interpreted operations. The uniform set of maps is obtained by quantifying over representatives at the named table $\mathcal Z$. Thus induction on *internal*, not just standard, tree codes applies.

By [the one-row argument §§3–6](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/one-row.md), continued through the adjacent-cut and lifting arguments, that fixed set theory proves the arithmetical reflection instance needed here. In particular from $A(p,e)$ the interpreted arithmetic obtains some $w$ satisfying $B(e,w)$. Equivalently apply the soundness proof in the forced rank model with unchanged natural numbers to this fixed proof checker. The internal number $w$ has a ground number representative, contradicting the corresponding negative constraint. This proves the lemma.

Only ordinary countable presentations enter the *external* proof of this lemma. Second-order arithmetic suffices for the quotient and satisfaction constructions. A set of natural numbers codes an assignment, relations and canonical representatives are arithmetically defined, and $S$ already supplies satisfaction for the external auxiliary formulas. The fixed derivation in the interpreted set theory is used through its usual logical soundness for the quotient. No appeal to an actual well-founded model of ZFC or to the external existence of a large cardinal is involved in the countable-model lemma.

## 4. The remaining estimate

The preceding argument is qualitative. Propositional compactness yields a finite inconsistent list if the interpretation goes through. To apply it to one fixed run requires a list whose cost in the second section fits that run. See [the transfer calculation](Transfer.md).
