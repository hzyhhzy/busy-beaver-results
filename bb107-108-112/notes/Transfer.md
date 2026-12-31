# The open step for one blank tape

[Notes](README.md) · [Sentinel simulation](Sentinel.md) · [Finite requests](Finite-interface.md) · [Ground clauses](Ground-bridge.md)

## The comparison we want

Let $T=\mathsf{ZFC}+I1$. Use the [fixed encoding](Finite-interface.md#1-codes-atoms-and-the-two-conclusions) and write $A(p,e)$ for validity of a proof with code $p$ of the specified blank-tape halting sentence of binary machine $e$. Write $B(e,w)$ if the machine has halted by step $w$. The code of $e$ is written out in the sentence. Let $t_0=1$, $t_{i+1}=2^{t_i}$.

The goal is to prove that the [112-state machine](../sentinel112/machine.tm) has a first halting time $n$ and that

$$
 \forall p,e\quad
 \bigl(A(p,e)\land \operatorname{length}(p)\le t_{10}\bigr)
 \ \Longrightarrow\ \exists w<n\ B(e,w).
$$

All programs in this comparison share a single cutoff. Ruling out a short proof just for Sentinel would address the special case where $e$ codes Sentinel itself. No step of the machine inspects proofs. Their role is to specify the comparison class.

## A sufficient condition

Suppose a halting computation yields an order $m\le n$ with a winning mathematical Sentinel scan at position 3. The [controller argument](Widths.md) explains how to extract an order from a successful width. Let $c_i=f_1^i(0)$ in this table and let $E$ be such that $c_E<m$ and the one-row stream wins on every position through $c_E$. The [last-cell argument](Sentinel.md#1-fixed-input-theorem) proposes $E=u-1$ whenever $u\ge2$ and $2u+6\le c_4$.

Use the fixed ground clauses of [the ground problem](Ground-bridge.md#1-a-fixed-ground-problem). The clauses include two names $p,e$, a positive proof check, and a negative halting check for every witness term. Neither the clauses nor a proposed finite contradiction need to be chosen separately for each actual proof. For an inconsistent list of these instantiated clauses let $b$ count its expanded syntax including term and template annotations. Define

$$
 T_0(x)=x,\qquad T_{j+1}(x)=2^{T_j(x)},\qquad
 U(b)=\max\{t_{100},2^{(b+1000)^4}\}.
$$

**Conditional reduction.** Assume the finite valuation argument in [the ground problem, section 2](Ground-bridge.md#2-cost-of-any-such-certificate-with-no-search-bound). If $E>t_{120}$ and one such inconsistent list satisfies $T_{18}(U(b))<E$, the desired uniform implication holds with $w<m$.

Indeed, take a proof of the stated length. The byte encoding gives $p<2^{8t_{10}+1}<t_{12}$, and likewise $e<t_{12}$ since the code is explicit. Assume $B(e,w)$ fails at every $w<m$. Interpret the two distinguished names by these actual codes. The positive check is true, and each negative check is true because the supplied number domain stays below $m$. Under the displayed resource condition the finite valuation argument satisfies the entire list. This contradicts its propositional inconsistency. The same list and order work for every pair $p,e$. In particular, there is no need to choose a fresh OLS input for each proof.

## Why the conclusion is still open

The [countable-model argument](Ground-bridge.md#3-the-fixed-countable-model-lemma) aims to rule out a simultaneous solution of all the clauses. Even granting that argument and applying compactness, the result has the form “there exists a finite inconsistent list.” The inequality above asks **how large that list is relative to the one table reached by this machine**. An estimate on an arbitrary search for it is unnecessary. One sufficiently small certificate would suffice.

[Cut elimination](Extraction.md) gives a second formulation. A derivation of a fixed reflection sentence for $T$ in a specified auxiliary theory can yield the required list. The missing estimate is a certified cost for such a derivation or a direct list that fits the available $E$. The finite interpretation also relies on the cited label and stream arguments. Finally, a complete Busy Beaver claim requires a proof of halting for the numbered machine under the stated assumptions and the connection between its running time and the successful width. The tests do not provide those implications.

Running ordinary OLS over every natural input has no last trial. A finite initial segment has a last one, but then the same issue remains. One must justify that its largest available stream covers the needed witnesses.
