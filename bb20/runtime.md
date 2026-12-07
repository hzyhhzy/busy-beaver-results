# A 20-state, 2-symbol machine running longer than the BB(20) entry in revision 12390

[Construction and bounds](README.md) · [Machine](root-20.bbchallenge.txt) · [Standalone verifier](verify_runtime.py) · [Full runtime estimate in Chinese](runtime.zh-CN.md)

The reference here is the [BBChallenge Champions entry in revision 12390](https://wiki.bbchallenge.org/w/index.php?title=Champions&curid=127&diff=12390&oldid=12389). Both machines start in state A on an all-zero two-way infinite tape. Z denotes the separate halt state.

~~~text
0LR1RT_1LQ1RR_0RN0LI_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RR_1LP1LH_0LQ0LP_1RS0RS_0LQ1RF_1RO1LM_0RD1RC_1RB0RB_1LT1RN_0LL1RA
~~~

The changes from that entry are

| Read | Before | After |
|---|---|---|
| B0 | 1LC | 1LQ |
| C0 | 0RD | 0RN |
| C1 | 1RE | 0LI |
| O0 | 0RN | 0LQ |
| Q1 | 1RO | 1RC |

At step 232 both machines are in state M with the head at 2. The set of 1 positions is exactly $\{-10,-9,-6,-5,-3,-1,0,1,5,7\}$ in each case.

Use the [original forest invariant and halting proof](https://github.com/hzyhhzy/busy-beaver-results/blob/e003bff313bb43732f23c32fc07896c8fc6106b6/bb20/README.md). The initial data word is $1212232$ with width 9 in the two-bit alphabet $0=00,1=01,2=10,3=11$. In the state names of revision 12390, a pair action starts on the right bit for M, L, D, E and on the left bit for N, F, R, T. Run until the first exit from the pair or the first halt. The allowed input words for each state are listed below.

~~~text
M 0123    N 0123    L 0123    D 123
F 013     R 0123    T 02      E 123
~~~

The states M, N, L, D, F, R, T, E above correspond respectively to scan roles S, P, B, R, K, A, F, T in the [forest proof](README.zh-CN.md). The verifier also checks the connection to the original forest machine. Interchange its state names A and R and translate the start to position $-1$. Its initial state is now called R. At step 209 it reaches the common configuration, and all 27 pair actions have the same output bits, exit positions and next states on all three machines.

Between revision 12390 and the new table, only one duration changes. When M enters 01 from the right, the old path uses M1, P0, O0. The new path uses M1, P0, O0, Q1, C0. Both write 10 and exit right into N. The new path takes five steps in place of three.

Induction over the pair actions gives identical halting configurations. If $V$ counts occurrences of the changed pair action after step 232 and the two running times are $T$ and $T_+$, then

$$
T_+=T+2V>T.
$$

For strictness, the reference machine has already used this action 6224 times at step 187566. The new machine reaches that same configuration at step 200014. Run `python -B verify_runtime.py` with Python 3.10 or later to check the tables, the common entry, all allowed pair actions and two shared checkpoints.

The [full estimate](runtime.zh-CN.md) gives $|T_+/T-44/39|<10^{-100}$. If $T_0$ is the original repository machine's runtime, then $0<T/T_0-1<10^{-100}$ and $|T_+/T_0-44/39|<10^{-100}$. Thus the new table runs for about 12.82% more steps than either predecessor. All three machines finish with the same number of 1s and satisfy the same [sharpened growth bounds](bounds.zh-CN.md).
