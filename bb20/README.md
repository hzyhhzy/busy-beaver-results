# A 20-state binary forest machine · [中文版](README.zh-CN.md)

[BBChallenge string](root-20.bbchallenge.txt) · [Numbered transition table](root-20.tm) · [Finite checks](verify.py) · [Construction and lower bound](README.zh-CN.md) · [Forest lemmas](forest.zh-CN.md) · [Upper bound](upper.zh-CN.md)

On an all-zero, two-way infinite tape, this machine halts with $U$ ones after $T$ steps. In particular,

$$
 \boxed{BB(20)>F_{\omega^{\omega^{\omega^2+1}+1}}(100)}.
$$

The same lower bound holds for $\Sigma(20)$, the maximum number of ones left at halt. The argument 100 comes from the proof. The machine starts with no input. For this particular transition table, the output and running time also satisfy

$$
 F_{\theta_4}(1)<U\le T<F_{\theta_4}(2),
$$

$$
 F_{\varepsilon_0}(3)<U\le T<F_{\varepsilon_0}(4).
$$

Both upper bounds apply only to this machine. Every step can add at most one new one, so $BB(20)\ge T\ge U$.

## Conventions

Set $\theta_0=1$, $\theta_{k+1}=\omega^{\theta_k}$ and $\varepsilon_0[n]=\theta_n$. Expand the last copy of a Cantor normal form term. Replace $\omega^{\delta+1}$ by $x+1$ copies of $\omega^\delta$ and recurse into a limit exponent. We use

$$
 F_0(x)=x+1,\qquad F_{\xi+1}(x)=F_\xi^{\,x+1}(x),
 \qquad F_\lambda(x)=F_{\lambda[x]}(x).
$$

Start in A at position 0. Read the two actions in each block in order of scanned symbol 0, 1. Each action writes a bit, moves one cell, and enters a new state. The working states A through T correspond to 0 through 19. Z halts in the single-line format. The numeric table uses H for halt.

~~~text
1RB0RB_1LC1RA_1LD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RR0RS_0RN1RF_1RO1LM_0RD1RO_1RT1RN_1LT1RN_0LL0RB
~~~

## Construction and proof outline

1. **Tape representation.** A pair of bits codes one parenthesis. Encode a forest by its preorder traversal, omit all final closing parentheses, then omit the last opening parenthesis. This hides the last leaf. A separator and a run of spare pairs record the available width $h$. The eight scan roles share twenty binary states. The shortest copy finishes by matching the last pair for the next round. Root deletion reuses the copy reader, including a special exit for the last two isolated roots. [Pair actions and proof](README.zh-CN.md)
2. **Descent.** Delete a final isolated root. Otherwise replace the parent of the last leaf by copies of the same tree with that leaf removed. Stop at the first opening parenthesis beyond the tape width, allowing a partial final copy. The width grows on every copying step. A tree has value $\omega^\delta$ where $\delta$ is the natural sum of its children's values. This measure decreases strictly on each round. Every earlier prefix is visited because a step discards at most the final vertex. [Forest dynamics](forest.zh-CN.md)
3. **Width.** After 209 steps the depth sequence is $0123445$ at width 9. After another 200 rounds the machine has taken 186,445 steps and the width is 178. At prefix lengths 26 and 20, the last four vertices form a tree $0123$. For a tree after $p$ earlier vertices, deleting it raises the width to at least $2p+6(5/4)^{\lfloor(h-2p)/6\rfloor}$. With $p=22,16$ the two exponents are at least 22 and 100. The width therefore exceeds $6\cdot10^9$.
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

## Reproduce the finite part

Run the following in this directory with Python 3.10 or later and assertions enabled. The script uses only the standard library.

~~~sh
python -B verify.py
~~~

It checks the two transition formats against each other, 26 pair actions, the halt exit, the fused match, 4,854 small rounds, and the complete tape at each of the first 200 round boundaries. It also checks the prefix values, coefficient norms, width threshold for 100 and integer estimates for the larger towers. The linked Chinese proofs establish termination and growth for the full run.
