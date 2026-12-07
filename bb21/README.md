# A 21-state forest machine with two restarts · [中文版](README.zh-CN.md)

[BBChallenge string](relay-21.bbchallenge.txt) · [Numbered table](relay-21.tm) · [Machine checks](verify.py) · [Numerical checks](verify_bounds.py) · [Full bounds in Chinese](bounds.zh-CN.md) · [Local search](search/SEARCH.zh-CN.md)

$$
 \boxed{BB(21)>F_{\varepsilon_0}(F_{\varepsilon_0}(10\uparrow\uparrow(10\uparrow\uparrow8)))}.
$$

The machine starts in state A at position 0 on an all-zero, two-way infinite tape. It clears a small forest, uses the resulting tape width to build a comb, clears that comb, and does this once more. Each restart accounts for one application of $F_{\varepsilon_0}$. The same lower bound holds for the maximum number of ones at halt, $\Sigma(21)$.

Define $T_0=1$ and $T_{j+1}=10^{T_j}$. Thus $T_j=10\uparrow\uparrow j$ and the innermost argument is $T_{T_8}$. Write $u$ for the final number of ones and $t$ for the runtime. The [quantitative proof](bounds.zh-CN.md) also gives a matching cutoff for this particular machine.

$$
 F_{\varepsilon_0}(F_{\varepsilon_0}(T_{T_8}))<u\le t
 <F_{\varepsilon_0}(F_{\varepsilon_0}(T_{T_9})).
$$

The upper bound applies only to this table. In this expression, 8 is the largest integer the machine supports.

## Machine and conventions

The blocks below list working states A through U. Each block gives the actions on 0 and 1, in that order. An action writes a bit, moves one cell and enters the indicated state. Z halts. The numbered table uses 0 through 20 and H for halt.

~~~text
1LB1RZ_1RC0RC_1LD1RB_0RE1RF_0RG1LH_0LI0LJ_0RK1RL_1LE0LE_1LA0LM_0LN1LF_0LD0RO_0RO0RB_0LB1RP_0LG0LQ_1RR0RR_0LS1RM_1RT1LN_1LP1RO_1LQ1LU_0LG1RG_1LS0LS
~~~

Let $\theta_0=1$, $\theta_{i+1}=\omega^{\theta_i}$ and $\varepsilon_0[n]=\theta_n$. Replace the last copy of $\omega^{\beta+1}$ by $n+1$ copies of $\omega^\beta$ and recurse into a limit exponent. Function powers denote iteration.

$$
 F_0(x)=x+1,\qquad F_{\alpha+1}(x)=F_\alpha^{\,x+1}(x),\qquad
 F_\lambda(x)=F_{\lambda[x]}(x).
$$

## How the machine halts

**Ordinary rounds.** A preorder traversal writes an opening parenthesis on entry to a vertex and a closing one on exit. Remove the trailing closing parentheses and the last opening parenthesis. This leaves the last leaf implicit. Encode the four pairs $00,01,10,11$ as $0,1,2,3$. An unprocessed opening parenthesis is 1 or 2, a closing one is 3. For data $D$ at width $h>|D|$, the tape contains a control word followed by $0\,D\,0\,2^{h-|D|}$. Tape powers denote repetition.

A round deletes a final isolated root or copies the parent subtree of the last leaf with that leaf removed. The copy can end partway through a subtree. If the input depths are $UBd$ with $B$ starting at the parent, keep the prefix of $UB^\infty$ with opening positions $2i-d_i\le h$, counting from zero. The next width is the first omitted opening position. The [pair actions](README.zh-CN.md) implement the [forest rule](../bb20/forest.zh-CN.md). In the shortest copying case the eight-step move on $23[2]22$ produces $31022$ with the last pair already matched.

Give each tree value $\omega^\delta$ for the natural sum $\delta$ of its children's values. The natural sum over roots strictly decreases. Each round keeps the prefix before the final vertex, so every shorter prefix is eventually visited. A copying step retains at least one new vertex. Each of the three runs therefore reaches two isolated roots before it can empty.

**Blank-tape startup.** Let $J_i$ be a root with $i$ leaf children. After 1,420 bit steps, the control is 3 and the forest is $J_6 J_1$ at width 17. After 600 more forest rounds the total is 423,208 bit steps, the width is 136 and the forest is

$$
 J_4\,J_3^8\,J_1^2\,J_0^7.
$$

**The two restarts.** At the last two roots the scanner reads the pair just left of $310\,2^{h-2}$. The control word changes from 3 to 32 in 83 steps, then from 32 to 30 at the end of the next run in 69 steps. Both entries leave the copying head at $313\,2^{h-1}$. In 48 steps it replaces $313222$ by $232313$ and advances three pairs. Write $h-1=3v+r$. After $v$ iterations the last 13, 51 or 47 steps, according to $r=0,1,2$, append $23$ for $r=0$ or $232$ otherwise, and install the separator and spare pairs. The control 30 at the end of the third run halts in 27 steps, leaving four more ones than the final width. The [local identities](README.zh-CN.md) prove these statements by induction for all widths used here.

## Why the argument is so large

1. **Before the first restart.** Deleting the seven isolated roots and the two one-leaf trees raises the width to 140. Each of the eight three-leaf trees then induces the same integer recurrence. The four-leaf tree produces many more copies of that recurrence. Put $P_0(b)=b$ and $P_{i+1}(b)=10^{P_i(b)}$. Sections 1, 4 and 5 of the [width calculation](bounds.zh-CN.md) give the first terminal width $H$ as a multiple of six with

$$
 24F_3(P_7(96))<H<F_3(P_7(97)).
$$

2. **The combs.** At the two restarts, the incoming widths $h$ are respectively 0 and 2 modulo 6. For $d=\lceil h/3\rceil$ the new data are exactly $(232)^d$. The depths are $0,0,1,1,\ldots,d-1,d-1,d$. Side leaves supply width while the main chain remains intact. The [variable-index simulation](../bb20/forest.zh-CN.md) and pruning argument give terminal width greater than $3(F_{\varepsilon_0}(d-2)+2)$. For the other direction, after one round the forest value fits below $\theta_d$ with room for a [Hardy time bound](../bb20/upper.zh-CN.md). Applying both estimates twice gives

$$
 F_{\varepsilon_0}(F_{\varepsilon_0}(H/3-2))<u\le t
 <F_{\varepsilon_0}(F_{\varepsilon_0}(H/3-1)).
$$

3. **Tower height versus top exponent.** $P_7(96)$ has seven tens under 96. In contrast, $T_8=P_7(10)$ and $T_9=P_7(10^{10})$. Here $F_3(x)$ starts at $x$ and applies $F_2(y)=(y+1)2^{y+1}-1$ exactly $x+1$ times. Since $F_2(4y)>4\cdot10^y$ for $y\ge1$, we have $T_{T_8}<F_3(P_7(96))$. For $y\ge2$, $F_2(y)<10^y$. Starting at $N'=P_7(97)<T_9-10$ gives $F_3(N')<T_{9+N'+1}<T_{T_9}$. This proves the displayed cutoff. Each bit step adds at most one 1, so $BB(21)\ge\Sigma(21)\ge u$.

## Reproduce the finite checks

Run in this directory with Python 3.10 or later and assertions enabled. The scripts use only the standard library.

~~~sh
python -B verify.py
python -B verify_bounds.py
~~~

The first script compares the 42 transitions in both formats. It checks the pair actions, 3,224 small forest rounds, the startup and 600-round checkpoint, local read windows and 198 assembled widths for each control. The second checks small star descents, comb prefixes and integer estimates. The proofs for arbitrary widths use induction and ordinal descent.

The [three-transition search](search/SEARCH.zh-CN.md) is separate from the lower bound. Under its forest and startup filters, five other tables passed. All five reach the same final tape in fewer steps. This restricted search leaves open improvements using other behavior.
