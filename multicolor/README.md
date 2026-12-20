# Tri12 and Quad7 · [中文版](README.zh-CN.md)

See the [3–10 symbol results](../multicolor-e0/README.md) for the stronger Tri12 estimate and the new [Carry7x4](../multicolor-e0/Carry7x4.txt) bound $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$. This page retains the earlier bounds and comparisons.

Both machines start in state A at cell zero of an all-zero, two-way infinite tape. The state count excludes the halt state Z. The alphabet includes the blank. Each row gives $BB(n,m)\ge T>B$, where $T$ counts all steps including the halting transition.

| Lower bound $B$ (right side) | Transition table | Proof and checks |
| --- | --- | --- |
| $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ | [Tri12](tri/tri12.txt) | [Variable-length brackets](tri/README.zh-CN.md) · [Checks](tri/verify.py) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 9}(10^{24})$ | [Quad7](quad/quad7.txt) | [Single-cell brackets](quad/README.zh-CN.md) · [Checks](quad/verify.py) |

## Comparison with published bounds

[Champions revision 13076](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13076) has no separate $BB(12,3)$ entry. With only 12 states, Tri12 exceeds the numerical lower bound listed for **13 states and 3 symbols**. Quad7 improves the published lower bound for **7 states and 4 symbols**. The comparisons give no upper bound on the actual runtimes of those earlier machines. Both proofs await independent review and formalization.

Write $\omega\uparrow\uparrow k$ for a right-associated tower of $k$ copies of $\omega$. The [Wiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) convention for $f$ uses $n$ iterations and $\omega[n]=n$. The proofs use $F$ with $n+1$ iterations and $\omega[n]=n+1$. By the [conversion and pointwise comparison](../bb13-20/intervals.zh-CN.md), $f_\alpha(n)=F_\alpha(n-1)+1\le F_\alpha(n)$ for $\alpha<\varepsilon_0$ and $n\ge1$.

The two previous thresholds satisfy

$$
\begin{aligned}
 f_{\omega^2}(f_{\omega\cdot2}(17))
 &<f_{\omega^2}^{2}(241)<f_{\omega^2+2}(241),\\
 f_{\omega^2+1}^{2}(f_{\omega^2}(241))
 &<f_{\omega^2+1}^{3}(241)<f_{\omega^2+2}(241).
\end{aligned}
$$

In the first line, $\omega\cdot2<\omega^2$ and the smaller index has recursive maximum coefficient 2, so the comparison applies to $F$ at input 16. The second line follows by expanding the successor clauses. For $k=8,9$ the recursive maximum coefficient of $\omega^2+2$ is also 2, giving

$$
 f_{\omega^2+2}(241)=F_{\omega^2+2}(240)+1
 \le F_{\omega\uparrow\uparrow k}(240)+1
 < f_{\omega\uparrow\uparrow k}(10^{24}).
$$

## Proof and reproduction

Both machines encode ordered forests. Each round deletes a rightmost leaf and, for a non-root leaf, copies the remaining parent subtree. Tri12 uses two cells for an opening bracket and one for a closing bracket. Quad7 uses a single cell for each. The [forest lemma](../bb13-20/forest.zh-CN.md) proves termination by strict ordinal descent. The two proofs extract chains of ten and eleven vertices, yielding towers of heights eight and nine.

Run these checks from the repository root with Python 3.9 or later, standard library only, with assertions enabled.

~~~text
python multicolor/tri/verify.py
python multicolor/quad/verify.py
~~~

Tri12 checks 27 local windows and 40 rounds from the blank tape (5,492 steps). Quad7 checks 180 rounds (131,734 steps) against [Cap19's depth recurrence](../bb13-20/cap/verify.py). Each script checks 4,325 small examples, state and symbol coverage, and the width estimates. These are finite checks. The general arguments are in the linked Chinese proofs.

To repeat the searches, compile [tern.cpp](search/tern.cpp) with [blocks.hpp](search/blocks.hpp) and [c4.cpp](search/c4.cpp) separately as C++20 programs named tern and c4. Run the following optional commands in an empty output directory. The last column of each output contains candidate machines, including Tri12 and Quad7 respectively.

~~~text
tern 12 0 3 0 tern.txt 11 . 10:0112.202101
c4 quad.txt 12 800
~~~
