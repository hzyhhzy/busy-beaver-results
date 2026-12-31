# Using a single successful stream to answer finite requests

> [Status and dependencies](README.md) · Conditional paper argument. The size of a generic refutation remains to be certified.

[Permanent last cell](Sentinel.md) · [Stream and labels](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md) · [Cao 09](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf)

This note isolates a finite resource theorem and a fixed logical interface. Keep those two statements separate. The uniform implication from totality alone is insufficient for any particular machine.

## 1. Codes, atoms and the two conclusions

Set $t_0=1,\ t_{i+1}=2^{t_i}$, $L=t_{10}$ and $U=t_{100}$. Work externally with the ordinary natural numbers. Let $T=\mathsf{ZFC}+I1$, with I1 the assertion that a nontrivial elementary self-map of a set $V_{\lambda+1}$ exists, using satisfaction for the set structure. Fix an ordinary first-order Hilbert or tableau calculus. For example, use the Hilbert checking convention in Cao §3 with the ZFC schemes and the one extra axiom above. All names, variable indices and numerals must be spelled out in a finite alphabet. A proof of $l$ symbols from an alphabet of size at most 256, written as a byte string with one leading bit 1, has number $p<2^{8l+1}$. No charge on the *value* of a Gödel number is used.

Fix a conventional encoding of ordinary two-symbol machines by finite byte strings. Put $B(e,w)$ for the actual bounded computation test that machine $e$ on a blank tape has halted by step $w$. A window of $2w+1$ cells and the table of its successive contents and heads suffice. Exponentiation is allowed in bounded arithmetic, so the whole witness table is bounded by a fixed term in $w,e$. Put $A(p,e)$ for the actual numerical proof check for the sentence $\exists w\,B(\bar e,w)$ in $T$. The function substituting the numeral is primitive recursive and the check may also be used as a fixed primitive recursive atom, exactly as in Cao §§11.2 and 18.2. The atoms and their complements have rank zero on bottom numbers. An ordinary finite table may evaluate a predicate outside the range of its number domain.

Write $c_i=f_1^i(0)$ in the order-$m$ table. Let $E$ be a supplied index such that $c_E<m$ and the full one-row stream in [the Sentinel argument](Sentinel.md#1-fixed-input-theorem) succeeds at every input through $c_E$. That argument supplies $E=u-1$ for eligible $u$. Assume $E>t_{120}$ for the estimates below. We keep this resource requirement explicit.

1. **Finite resources.** The one table already provides a legal answer to every sequence of at most $U$ elementary requests below, with test ranks and side costs in the specified ranges. Arbitrary later requests may depend on all earlier answers. All actual bottom numbers remain below $m$. In particular if $A(p,e)$ is true for $p,e<t_{12}$, and no $w<m$ gives $B(e,w)$, no such finite dialogue can force a contradiction from a named proof and rejection of every named halting witness.
2. **Uniform implication.** If there is one refutation of the generic challenge within the designated resources, every allowed $T$-proof of at most $L$ symbols yields an actual halting time below $m$. We assume that the specified sentence contains the code of its machine, with $e<t_{12}$. The same refutation must work for all such $p,e$.

The finite columns, costs and tradeoff will be proved below. The existing papers give a qualitative reason why the generic challenge has a finite refutation. A complete line-by-line numerical bound for that fixed logical derivation has not been certified here. This distinction matters for the final numerical application.

## 2. Sizes of the finite stage system

Use [the stream reflection construction, §§2–6](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md), with one fixed choice

$$
 H=10U+100,\quad \Delta=1+H2^H,\quad
 s=t_{105},\quad F=t_{104},\quad b_s=c_{t_{109}} .
$$

Here $s$ is a stream time, and $m$ is the table order. Let $D_0=J^2$ followed by the one-row stream with first two reads of each new cell replaced by squares. Use $g(t)$ as in [the mark-1 proof](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/one-row.md). No cap on the number of cells is imposed.

For the first cell its history after $r$ scans has the right factor $L^r$, by the own-read factorization. Its next moved position is therefore at least $L^r(1)=c_{r+1}$ until saturation. Later reads have no smaller first moved positions. Consequently all rounds at $t\ge s$ fix through $c_H$. The number domain at $s$ is $0,\ldots,\lfloor(s-H-1)/\Delta\rfloor$, which contains every number through $t_{12}$. All subsequent domains contain it too.

The total number of reads before stage $s$ is less than $s^2$. If previous word lengths sum to $b$, the next length is at most $b+1$. Hence $g(s)\le2^{s^2}+2<t_{107}$. Take all four low cells, all thirteen high cells, the early chain of length above the fixed comparison cost for Eq, and a tail of $F$ edges. Their orbit indices are bounded by $g(s)+(F+40)\Delta<t_{108}$, allowing a full column before and after each designated region. For the early chain one may budget another $F$ without changing the bound. The comparison cost estimate of §3 applies with Eq a fixed formula of depth less than 100. All these coordinates are available below $b_s$.

Indeed $t_{110}<E$ and $c_{t_{110}}$ is unsaturated by hypothesis. The full run from that input has height at least $c_{t_{110}}-s>b_s$ when time $s$ is reached, since each subtraction costs one and adjacent unsaturated orbit entries differ by at least one. It therefore bounds all retained iterations

$$
  b_{t+1}=D_t(b_t)-1,\qquad b_t>c_{g(t)} .
$$

They terminate and all actual computations of the needed rows can be carried out by projection from order $m$. In particular for every retained stage

$$
 d_t=\left\lfloor(t-H-1)/\Delta\right\rfloor < t\le g(t)
       \le c_{g(t)} < b_t <m .
$$

The strict cutoff and the number-domain bound are crucial. One does not need an upper bound on the total count of retained stages provided in advance.

## 3. Requests in one finite realization

Use the *finite* tests, slots, labels, row codes, records and synchronized early and late columns of Cao §§10–16.1, with time and transport as in [stream reflection](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md). A list of commitments consists of admissible names of the respective sorts, prescribed tests on them, paired images, entries of named tables and sources of named records. A realization of the list here always lies in the one finite system above, possibly at a later stage with a new accumulated factor. Keep the early columns and a consecutive segment of the original synchronized tail. Columns may only be deleted at either end of this tail. Advancing the first column extends every existing name and preserves all commitments. For simultaneous action, use the updated local factor and the row of the transported code. Existing numbers have the same numerical values, including proof and machine codes.

Use tests of rank at most $H-4$ and formulas of logical depth at most $U$. Auxiliary formulas have the signature in Cao §§11.2, 15.2, extended only by fixed numerical predicates. In particular there is no map symbol under the auxiliary quantifiers. Negative and positive formula tests have rank at most $8+2d$ at depth $d$ from the displayed commands in Cao (5). The conflict cost for both signs or both rejections is at most $3\cdot4^d$ by Lemma 12.1, starting at 1 with recurrence $4c+5$. For guarding a pair of inputs one more application of that argument suffices, and a further fixed number of compressions compares either sign with its guarded version. Take $g\le 1000\cdot4^{d+2}$ for these comparisons. Even using instead $g=4^{10d+30}$ gives

$$
        h_\varphi=2\cdot6(2g+2)+10g+50 < A_0=2^{100U+1000}
$$

for the record cost of Cao §15.1. $A_0$ also covers the fixed costs for equality, pairings, two-edge composition, admissible upper bounds for cells, and the rank-one number successor test.

An elementary request is one of the following operations, each with previously named parameters.

* Name the actual existing entry of a record table at a named index. Name an already available number or corresponding bottom label, a parameter's actual cell, or an existing sequence coordinate. This includes the canonical sequence of marked cells. For each designated entry one can require its actual coding equations.
* For a valid row code name the paired image of a tuple. At the next column take the actual image and remove one edge. Pairings remain valid across later edges by slot composition. Validity and other primitive recursive predicates on named numbers have their actual values. A code that is newly available after a stage change is computed at that stage and does not require a pre-existing external index.
* For $d,P^\ast d<c$ name a comprehension record with the present source, and retain its source data as in Cao §16.1. Allow $A_0$ edges to reach the cost of Lemma 14.1. If the inequalities are in question, pair the cutoff first and test them on their actual cells. A record assertion is evaluated only on later arguments that have actually been named and paired. The record formula has no symbol for the map substituting its first argument.
* Decide a command $[z;\Gamma]$. Either commit to the command, or name witnesses and commit to $\Gamma$. All bound variables must have their full admissibility in the premises, with constant truth for bottom-number variables. For an internal command involving only low admissibility one can ask the empty binding $[A]$ on the entire test $A$. Failure then supplies $A$, not a low-admissible witness name. Test decisions always include this empty-binding option.

**Finite decision lemma.** For an admissible command of rank $a$, if $2r+1$ edges are available, either answer can be replaced by a legal answer retaining at least $r$ edges. More precisely, there exists at least one of the two legal answers with this reserve. Test the command after advancing $r+1$ edges. If true, keep it there. Otherwise use the refuting arrow $D$ and witness tuple. Let $Q$ be the position-$a$ witness for the composite edge from column 0 to column $r+1$. In Cao's notation,

$$
 DQ U^r_H < DQ U^{r+1}_0
          \le D U^{r+1}_a < b_v .
$$

Thus $DQ$ transports the entire first $r$ edges and the early columns to the target stage $v$. It agrees with the image of the refuting instance on the first $a$ entries of the starting prefix. For old names $Q$ acts by extension because it fixes everything below the first time. All premises have rank at most $a-1$, so the actual refuting witnesses work over the transported prefix. Slot composition and covariance preserve all prior commitments, including the specified record sources and earlier pairings. This is the finite step behind Cao's openness proof, with the reserve explicit.

For a terminal budget $A_0$, budget recursively $R_0=A_0$, $R_{j+1}=2R_j+2A_0+2$. Then every sequence of $j$ legal requests can be answered with at least $A_0$ edges left. No assumption about the number of options at any request has been used. In particular,

$$
 R_U < (4A_0+4)2^U < t_{103}< F.
$$

The same argument permits arbitrary decision trees of this depth, with distinct answers leading to distinct further requests. This supplies one joint realization along the answered branch. It does not assert that incompatible branches coexist.

## 4. What counts as a finite contradiction

Use the usual local tests. A branch closes when the recorded information has a finite conflict proof with at most $A_0$ tail edges, in the sense of Cao §§10–15, 17–18. For clarity, the following are valid examples and sufficient conventions for a fixed transfer proof.

* Numerical comparisons, successor and arithmetic graphs, and bounded or primitive recursive predicates use actual numerical truth. All their arguments are named bottom numbers. A label cannot have two incompatible actual cell assignments. The same applies to sequence evaluations.
* A test and its rejection conflict immediately by the identity arrow. Both signs or both rejections of a formula close by Lemma 12.1. The clauses for logical operations use the commands in Cao (5). If a witness to a positive existential is needed, decide its inner exclusion command. The exclusion is incompatible with the positive sign, leaving the witness answer. A negative existential can be contradicted by an admissible witness with the positive sign after rejecting its opposite. Conjunction and negation use the same rules with empty bindings. These operations need explicit requests when their needed tests are absent.
* For a pair of named tuples and their chosen images, opposite signs of the same formula conflict after one transfer by the designated row, extension of the image names and complementarity. For codings of the same row or compositions agreeing as **row numbers**, extend to the second successor and apply the same argument to Eq. Low-label fixation uses the preorder and monotonicity as in Cao §17.1. To compare a record reading with a formula sign use the actual pairing at its input and the record cost of Lemma 14.1. In every case the conflicting tuple of names must be present.
* Missing bottom successors conflict with the rank-one arrow of the stream construction's §4. A failed induction instance with named counterexample and the step command of Cao (10) conflicts by the $d_t$ short edges **inside** one ordinary column. These do not consume $d_t$ synchronized tail edges. A failed bounded-quantifier arithmetic instance with a named endpoint uses its actual bounded witness and the exclusion command, as in Cao §18.1. Arithmetic graphs at existing inputs are tested with their actual output when named.

One may restrict all terminal conflicts to the indicated checks. Tests with parameters denoting possible future names are not allowed. In particular the numerical challenge below is answered by actual values at whatever stage a new name is produced.

## 5. The generic challenge and the proof-length application

Use two distinguished number names $p,e$ with $A(p,e)$ accepted. The second rule of the challenge rejects $B(e,w)$ for **each number name $w$ as it is introduced**. These commitments are at the level of actual numerical tests in a finite realization. The initial proof and machine numbers in a generic refutation are opaque variables. The recipe must work uniformly, with no testing of all standard proofs by external means. Allowed branches use the elementary requests of §3 and the finite conflicts of §4. The initial low and high representatives and the fixed record table are available as in Cao §16.1. The number of requests, test ranks, formula depths and terminal costs are its four resources. This formulation avoids placing the entire map operation into the auxiliary first-order language.

Assume a refutation with at most $U$ requests on a branch, ranks at most $H-4$, formulas of depth at most $U$ and terminal costs at most $A_0$. Suppose a $T$-proof of length at most $L$ establishes halting of a machine $e$, with $e<t_{12}$. Its number $p$ is less than $t_{12}$ by the encoding in the first section. Name $p,e$ in the initial number domain. Their values are constant under all future transitions and the positive initial check is valid. If the machine had no halting time below $m$, the negative commitments would also be valid, since every actual witness name denotes some $w\le d_t<m$. The preceding request and conflict arguments now allow every prescribed move to be answered and preclude any terminal conflict. This contradicts the assumed refutation, giving a real halting time less than $m$ for the machine.

## 6. What remains of the fixed overhead

The qualitative interface is the *fixed* argument of Cao §§16–27 and the [stream interpretation §§7–10](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/reflection.md#7-output-of-the-label-and-quotient-arguments), continued through the [one-row construction](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/one-row.md) and [choice recovery §6](https://github.com/hzyhhzy/laver-table-results/blob/c5eee1352919ab6f750a8565411b2ae262a7f794/blty/choice.md#6-what-returns-to-the-ground-model). In the resulting interpretation, an actual code for a proof of a machine's halting produces an internal bottom-number witness. Numerical predicates on that witness are read back by a common realization. The forced set with the original natural numbers gives soundness even for internal proof codes. The formula needed to make that conclusion is fixed independently of the particular $p,e$.

Here is the usual qualitative compactness argument. Enumerate all legal requests on the names so far. Decide all relevant signs, pairings, table evaluations and record requests fairly. In the absence of any finite refutation at any resource level, finite branching with canonical fresh names and sign choices gives a branch meeting the requests while avoiding all finite conflicts. At this qualitative step retain only the finite relational information, without assigning external numeral values to the opaque names. All finite conflicts used in §4 are schematic, including incompatible finite arithmetic diagrams. The sign clauses give the auxiliary quotient, and the cited fixed interpretation then gives the internal witness, a contradiction. No unbounded-width input bound is lost at the arithmetic end of the present construction.

The remaining cost is that of translating the fixed interpretation into this finite request calculus. The qualitative argument supplies no explicit bound on that cost. The [ground problem](Ground-bridge.md) gives an alternative way to state the missing estimate.
