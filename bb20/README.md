# A 20-state binary forest machine · [中文版](README.zh-CN.md)

[BBChallenge string](root-20.bbchallenge.txt) · [Numbered transition table](root-20.tm) · [Finite checks](verify.py) · [Construction and lower bound](README.zh-CN.md) · [Forest lemmas](forest.zh-CN.md) · [Upper bound](upper.zh-CN.md)

On an all-zero, two-way infinite tape, this machine halts with $U$ ones after $T$ steps. Set

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad
 \beta=\omega^{\omega^{\omega+2}+1},\qquad
 \gamma=\omega^{\omega^2+1}.
$$

Then

$$
 \boxed{BB(20)\ge T\ge U>F_\alpha(F_\beta(F_\gamma(100)))}.
$$

The same lower bound holds for $\Sigma(20)$, the maximum number of ones left at halt. The [sharper analysis](bounds.zh-CN.md) retains eight trees at round 200 and uses the outer three functions for this estimate. It applies to the original repository machine, the machine from Champions revision 12390 and the current machine. For this particular transition table, the output and running time also satisfy

$$
 F_{\theta_4}(1)<U\le T<F_{\theta_4}(2),
$$

$$
 F_{\varepsilon_0}(3)<U\le T<F_{\varepsilon_0}(4).
$$

Both upper bounds apply only to this machine. Every step can add at most one new one, so $BB(20)\ge T\ge U$.

Compared with the BB(20) machine in [Champions revision 12390](https://wiki.bbchallenge.org/w/index.php?title=Champions&curid=127&diff=12390&oldid=12389), this machine runs for about 12.82% more steps. Both machines halt with the same tape and head position. Each time scan role S reads the pair $01$, the new table takes two extra steps. [Proof of strict improvement](runtime.md) · [Full runtime estimate](runtime.zh-CN.md) · [Local search scope](search/SEARCH.zh-CN.md)

## Conventions

Set $\theta_0=1$, $\theta_{k+1}=\omega^{\theta_k}$ and $\varepsilon_0[n]=\theta_n$. Expand the last copy of a Cantor normal form term. Replace $\omega^{\delta+1}$ by $x+1$ copies of $\omega^\delta$ and recurse into a limit exponent. We use

$$
 F_0(x)=x+1,\qquad F_{\xi+1}(x)=F_\xi^{\,x+1}(x),
 \qquad F_\lambda(x)=F_{\lambda[x]}(x).
$$

Start in A at position 0. Read the two actions in each block in order of scanned symbol 0, 1. Each action writes a bit, moves one cell, and enters a new state. The working states A through T correspond to 0 through 19. Z halts in the single-line format. The numeric table uses H for halt.

~~~text
0LR1RT_1LQ1RR_0RN0LI_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RR_1LP1LH_0LQ0LP_1RS0RS_0LQ1RF_1RO1LM_0RD1RC_1RB0RB_1LT1RN_0LL1RA
~~~

## Construction and proof outline

1. **Tape representation.** A pair of bits codes one parenthesis. Encode a forest by its preorder traversal, omit all final closing parentheses, then omit the last opening parenthesis. This hides the last leaf. A separator and a run of spare pairs record the available width $h$. The eight scan roles share twenty binary states. The shortest copy finishes by matching the last pair for the next round. Root deletion reuses the copy reader, including a special exit for the last two isolated roots. [Pair actions and proof](README.zh-CN.md)
2. **Descent.** Delete a final isolated root. Otherwise replace the parent of the last leaf by copies of the same tree with that leaf removed. Stop at the first opening parenthesis beyond the tape width, allowing a partial final copy. The width grows on every copying step. A tree has value $\omega^\delta$ where $\delta$ is the natural sum of its children's values. This measure decreases strictly on each round. Every earlier prefix is visited because a step discards at most the final vertex. [Forest dynamics](forest.zh-CN.md)
3. **Width.** After 232 steps the depth sequence is $0123445$ at width 9. After another 200 rounds the machine has taken 200,014 steps and the width is 178. At prefix lengths 26 and 20, the last four vertices form a tree $0123$. For a tree after $p$ earlier vertices, deleting it raises the width to at least $2p+6(5/4)^{\lfloor(h-2p)/6\rfloor}$. With $p=22,16$ the two exponents are at least 22 and 100. The width therefore exceeds $6\cdot10^9$.
4. **Simulation.** Wait for the first eight vertices $01234432$. Their tree needs no padding under the [simulation lemma](forest.zh-CN.md). For parameter 100 the sufficient width is $32(100+2)(8+4)=39168$. The subtrees at depth 3 have values $\omega^2$ and $1$. The forest below the root has value $\alpha=\omega^{\omega^{\omega^2+1}+1}$. The simulation gives final width at least $F_\alpha(100)$, and the halt routine leaves strictly more ones than that width.
5. **Sharper bounds.** Keeping the first two trees gives an additional inner function. For an upper bound, let $\rho$ be the forest value, $t$ the elapsed time, and $n\ge t+32h+100$ at a round boundary. Updating $n$ by $F_2$ pays for a whole round of binary steps. The Hardy value $H_{\omega^2\cdot\rho}(n)$ cannot increase. Reading the first two trees and bounding all remaining depths at round 200 gives the interval below. [Lower-bound calculation](README.zh-CN.md) · [Upper-bound proof](upper.zh-CN.md)

$$
 \alpha=\omega^{\omega^{\omega^2+1}+1},\qquad
 \beta=\omega^{\omega^{\omega+2}+1}.
$$

$$
 F_\alpha(F_\beta(10\uparrow\uparrow9))<U\le T<
 F_\alpha(F_\beta(F_{\theta_3}(10^6))).
$$

### Sharpening the inner bound

At round 200, the first 48 vertices encode eight complete non-star trees. The first three give $\alpha,\beta,\gamma$. Removing the remaining eleven stars leaves enough width to simulate the eight functions, starting at an input that the proof bounds using integer recurrences. The five innermost functions together supply more than 100 to $F_\gamma$. This improves the previous estimate $F_\alpha(F_\beta(10\uparrow\uparrow9))$ for all three tables. The [detailed bounds](bounds.zh-CN.md) also place their runtimes below $F_{\alpha+1}(1)$.

## Reproduce the finite part

Run the following in this directory with Python 3.10 or later and assertions enabled. The script uses only the standard library.

~~~sh
python -B verify.py
python -B verify_bounds.py
~~~

The first script compares the two transition formats and checks 26 pair actions, the halt exit, the fused match, 4,854 small rounds and the complete tape at each of the first 200 round boundaries. It checks the prefix values, coefficient norms and width estimates, then runs [the timing checks](verify_runtime.py) for all 27 legal pair actions including halt. The [second script](verify_bounds.py) checks the common configuration of all three machines at round 200, the eight ordinal indices and the integer estimates for the sharper bounds. The linked Chinese proofs establish termination and growth for the full run.

To replay all 33,820 startup tests for the retained tables, run `python -B search/recheck.py --all-starts`. See the [search notes](search/SEARCH.zh-CN.md) for the search space and instructions to reproduce the enumeration.
