# A 21-state binary forest machine with one restart · [中文版](README.zh-CN.md)

[BBChallenge string](relay-21.bbchallenge.txt) · [Numbered transition table](relay-21.tm) · [Finite checks](verify.py) · [Full proof in Chinese](README.zh-CN.md) · [Shared forest lemmas](../bb20/forest.zh-CN.md)

$$
 \boxed{BB(21)>F_{\varepsilon_0}(F_{\omega^2}(100))}.
$$

The machine starts in state A at position 0 on an all-zero, two-way infinite tape. It runs a forest computation twice. The width $H$ left by the first run determines the length of the initial chain for the second run. The proof gives $H\ge F_{\omega^2}(100)$ and a final count of ones $U>F_{\varepsilon_0}(H)$. Thus the displayed lower bound holds for $\Sigma(21)$ as well. No input is written on the starting tape.

## Machine and conventions

The 21 blocks below correspond to working states A through U. In each block the two actions are for reading 0 and 1, in that order. Each action writes a bit, moves one cell and enters a state. Z halts. The numbered table uses states 0 through 20 and H for halt.

~~~text
1LB0LB_1LC1LA_1RD1LE_0RF1RG_1LH0LC_1RI0RJ_0RK1RL_0RL1RK_1RM1RF_1LM1RF_0RN0RF_1RO0RP_0LB0RQ_1LR1RS_1LT1RZ_1RQ0RQ_1LN1RP_0RG1LT_0LA0LU_1LR0LR_0LE1LS
~~~

Put $\theta_0=1$, $\theta_{k+1}=\omega^{\theta_k}$ and $\varepsilon_0[n]=\theta_n$. A fundamental sequence replaces the final copy of $\omega^{\delta+1}$ by $x+1$ copies of $\omega^\delta$ and recurses into a limit exponent. The hierarchy is

$$
 F_0(x)=x+1,\qquad F_{\xi+1}(x)=F_\xi^{\,x+1}(x),
 \qquad F_\lambda(x)=F_{\lambda[x]}(x).
$$

## How the two runs give the bound

1. **Forest steps.** Tape cells are grouped into pairs. A parenthesis traversal records the forest, omitting the final leaf and all trailing closing parentheses. Spare pairs track the width. A step removes a final isolated root or copies the last leaf's parent subtree with that leaf removed, stopping at the width limit. A partial copy is allowed. Each copying step increases the width. Assign each tree the value $\omega^\delta$, where $\delta$ is the natural sum of its children's values. The natural sum over roots decreases strictly. Each run therefore terminates, and it visits every shorter prefix of any forest it reaches. [Pair actions](README.zh-CN.md) · [Descent and simulation](../bb20/forest.zh-CN.md)
2. **First run.** After 187 binary steps the depth sequence is $01223$ at width 6. After 600 forest rounds, 574,657 binary steps have elapsed. The width is 180 and there are 80 vertices. At prefix lengths 22 and 12 the final four vertices form a tree $0111$. With $p$ vertices before it, removing such a tree gives width at least $2p+6(5/4)^{\lfloor(h-2p)/6\rfloor}$. The two choices $p=18,8$ give exponents at least 24 and 100. The width then exceeds $6\cdot10^9$.
3. **Inner function.** Wait until just the first tree $0122$ remains. The forest below its root has value $\omega^2$. The simulation lemma needs width $32(100+2)(4+4)=26112$, so the first run ends with $H\ge F_{\omega^2}(100)>1024$.
4. **One restart.** A control bit to the left of the first forest enables a single restart. With $N=H+1$ spare pairs, a 15-step entry, $N$ shifts of 10 steps each and an 11-step exit produce a chain of $H+3$ vertices at width $H+3$. This consumes the control bit. When the second run empties its forest, the exit now halts in eight steps.
5. **Outer function.** Starting from the chain of length $H+3$, the last depth decreases while the preceding chain of length $H+2$ is preserved. The proof tracks the extra width gained during this descent. A four-vertex tree then supplies enough width for the simulation at input $H$. The resulting index is $\theta_H=\varepsilon_0[H]$. The halt routine leaves five more ones than the final width, and a binary step can increase the count of ones by at most one. The [long-chain argument and fixed-parameter comparison](README.zh-CN.md) give

$$
 BB(21)\ge\Sigma(21)\ge U>F_{\varepsilon_0}(H)
 \ge F_{\varepsilon_0}(F_{\omega^2}(100)).
$$

The first run can also be bounded more closely. Retaining five trees at the same checkpoint gives

$$
 H\ge F_{\omega^2}\!\left(F_{\omega+1}\!\left(F_6(F_4(F_1(10\uparrow\uparrow7)))\right)\right).
$$

## Reproduce the finite checks

Run the following command in this directory with Python 3.10 or later and assertions enabled. Only the standard library is needed.

~~~sh
python -B verify.py
~~~

The script compares all 42 transitions, checks 29 pair actions and 4,854 small forest rounds, tests the restart and halt routines, and replays the blank-tape startup and first 600 rounds. It also checks the integer inequalities for the width estimates. The general restart, termination and growth arguments are proved in the [Chinese text](README.zh-CN.md).
