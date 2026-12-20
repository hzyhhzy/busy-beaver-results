# Tri12 与 Quad7 · [English](README.md)

后续结果见[3 至 10 色完整表](../multicolor-e0/records.zh-CN.md)。原 Tri12 加强了下界，7×4 的新表 [Carry7x4](../multicolor-e0/Carry7x4.txt) 已给出 $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$。以下保留原结论及其比较版本。

两台机器都从全零双向带出发，A 读第 0 格，工作态数不含 Z。$T$ 为包括停机转移的总步数。下表给出 $BB(n,m)\ge T>B$，其中 $m$ 为含空白符的符号数。

| 下界 $B$（右端） | 转移表 | 证明与复核 |
| --- | --- | --- |
| $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ | [Tri12](tri/tri12.txt) | [变长括号编码](tri/README.zh-CN.md) · [复核](tri/verify.py) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 9}(10^{24})$ | [Quad7](quad/quad7.txt) | [单格括号编码](quad/README.zh-CN.md) · [复核](quad/verify.py) |

## 与公开下界比较

[Champions 第 13076 版](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13076) 没有单列 $BB(12,3)$。Tri12 用 12 态就超过了该版 **13 态三色**一行给出的数值下界。Quad7 提高了 **7 态四色**的公开下界。这里比较的是公布的数值，旧机实际总步数未在本文中给出上界。两项证明都尚未独立审阅或形式化。

$\omega\uparrow\uparrow k$ 表示 $k$ 个 $\omega$ 组成的右结合幂塔。小写 $f$ 按 [Wiki](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) 取 $n$ 次迭代和 $\omega[n]=n$。大写 $F$ 取 $n+1$ 次迭代和 $\omega[n]=n+1$。由[换算公式与逐点比较](../bb13-20/intervals.zh-CN.md)，在 $\alpha<\varepsilon_0$、$n\ge1$ 时有 $f_\alpha(n)=F_\alpha(n-1)+1\le F_\alpha(n)$。

两条旧下界的右端分别满足

$$
\begin{aligned}
 f_{\omega^2}(f_{\omega\cdot2}(17))
 &<f_{\omega^2}^{2}(241)<f_{\omega^2+2}(241),\\
 f_{\omega^2+1}^{2}(f_{\omega^2}(241))
 &<f_{\omega^2+1}^{3}(241)<f_{\omega^2+2}(241).
\end{aligned}
$$

第一行用 $\omega\cdot2<\omega^2$，较小下标的递归最大系数是 2，在 $F$ 的实参 16 处即可比较。第二行只要展开后继层。对 $k=8,9$，由于 $\omega^2+2$ 的递归最大系数也是 2，有

$$
 f_{\omega^2+2}(241)=F_{\omega^2+2}(240)+1
 \le F_{\omega\uparrow\uparrow k}(240)+1
 < f_{\omega\uparrow\uparrow k}(10^{24}).
$$

## 证明与复现

两台机器都按[森林引理](../bb13-20/forest.zh-CN.md)删去最右叶并复制父树。Tri12 的左括号占两格、右括号占一格，Quad7 的括号各占一格。每轮森林的序数严格下降，因而停机。两份证明分别提取十顶点链与十一顶点链，给出八层塔与九层塔的下界。

从仓库根目录运行，使用 Python 3.9 或以上版本和标准库，保留断言。

~~~text
python multicolor/tri/verify.py
python multicolor/quad/verify.py
~~~

Tri12 核对 27 个局部窗口和 40 轮空白带回放（5,492 步）。Quad7 核对 180 轮（131,734 步），共享 [Cap19 的深度递推](../bb13-20/cap/verify.py)。两台均检查了 4,325 个小例子、工作态和符号覆盖以及宽度下界。这些有限检查不代替一般证明。

以下可选命令在空白输出目录中运行。用 C++20 分别编译 [tern.cpp](search/tern.cpp)（依赖 [blocks.hpp](search/blocks.hpp)）和 [c4.cpp](search/c4.cpp)，生成 tern 和 c4。输出文件最后一列为候选机表，分别含 Tri12 和 Quad7。

~~~text
tern 12 0 3 0 tern.txt 11 . 10:0112.202101
c4 quad.txt 12 800
~~~
