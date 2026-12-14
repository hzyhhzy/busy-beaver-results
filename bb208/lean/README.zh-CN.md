# 208 态下界的 Lean 证明 · [English](README.md)

[转移表](../machine.tm) · [主定理](BB208.lean) · [核验脚本](check.py) · [纸面证明](../hierarchy.zh-CN.md) · [总览](../README.zh-CN.md)

对按次序排列的调用树所定义的层级，形式化的主结论是

```lean
theorem bb208 : successorFunction 255 < Binary.BB 208 := Fast.bb208
```

[Hierarchy.lean](Hierarchy.lean) 将 `successorFunction n` 定义为 `iter limitFunction n n`，也就是从 $n$ 开始，把极限层函数迭代恰好 $n$ 次。序和基本列都由构造明确给出。结合[第三部分第 2 节](../hierarchy.zh-CN.md)的序型辨认，即得

$$
BB(208)>F_{\mathrm{PTO}(Z_\omega)+1}(255).
$$

## 复现证明

需要 Python 3.10 或更高版本和 Lean 4.33.1。Lean 只用随工具链提供的标准库。已安装 Elan 时，在本目录运行

```sh
python -B check.py --replay
```

也可以加上 `--lean-bin PATH`，其中 PATH 是含 Lean 可执行文件的工具链目录。脚本逐行比较 [machine.tm](../machine.tm) 和 [Machine.lean](Machine.lean) 中 208 个工作态的两种动作，重新计算打包后的整数，在全新临时目录编译全部模块，然后审计 [BB208.lean](BB208.lean) 列出的定理。编译把警告视为错误，每次只用一个 Lean 工作线程。可选参数 `--replay` 通过工具链自带的 LeanChecker 源码，对唯一目标 `BB208` 执行 `--fresh`，从空环境开始重放包括依赖在内的全部声明。这一步需要带源码的 Lean 发行版。成功时末行显示

```text
Verified 65 modules and 12 theorem reports.
```

转移表打包等式和写出位串的等式不依赖任何公理。其余报告只列出 `propext`、`Classical.choice` 和 `Quot.sound`。没有额外假设算术可靠性、计算终止、证明强度或大基数公理。

## 主定理与覆盖范围

| `BBZ` 命名空间中的声明 | 内容 |
| --- | --- |
| [`machine`](BB208.lean) | 对这台机器从全零带开始的一次实际运行，给出下文整条不等式。 |
| [`bb208`、`large_input`](BB208.lean) | 起点 255 的 255 重迭代下界，以及起点 $2^{2048}$ 的更强指数塔下界。 |
| [`comparison`](BB208.lean) | 当 $n\ge3$，有 $B(n)<\mathrm{limitFunction}(n)<B(16n+19)$。右边对所有 $n$ 成立。 |
| [`dominance`](BB208.lean) | 对所定义的 $Z_\omega$ 演算中每个可证全的一元数值程序，`limitFunction` 最终严格超过它。 |
| [`Fast.not_provable`](Lower.lean) | `limitFunction` 自身没有这种全性证明。 |
| [`Paths.hierarchy`](Equations.lean) | 路径序是良序。其各切口上的函数满足零、后继以及共尾极限的方程。 |
| [`Paths.bounded_embedding`](UnionOrder.lean) | 对所表示的每个具有最小元性质证明的线性序，都存在一个固定高度，使其能严格嵌入并集中该高度的根以下。 |

[Language.lean](Language.lean)、[Arithmetic.lean](Arithmetic.lean) 和 [Calculus.lean](Calculus.lean) 显式定义了有限证明，包含外延、全概括和任意有限型的归纳。[FiniteProofs.lean](FiniteProofs.lean) 使用关于见证、输出和输入的有界算术检验来表示数值程序，要求它给出的关系恰好是相应函数的图像。[OrderProof.lean](OrderProof.lean) 用带存在见证的有界检验表示两个自然数之间的比较。良序命题排除非空但无最小元的集合。嵌入定理在标准解释下要求可比性，从给定证明推出秩的上界。

**关于序型。** Lean 构造了良序，给出基本列，证明具体数值界和从上述可证良序到该序的嵌入。反方向需对每个固定高度在有限阶算术内部证明相应根树的路径序良基。这一步保留为[纸面证明](../hierarchy.zh-CN.md)。Lean 中没有把它列为假设，也未形式化抽象序型的等号。关于可证全程序的支配定理独立于这个等号。

## 从整数程序到二色机

令 $H(0)=1$，$H(x+1)=2^{H(x)}$。$D$ 表示加速版整数程序，$B$ 表示原计数函数。对每个 $8\le n\le 2^{2048}$，**同一次运行**满足

$$
\begin{aligned}
BB(208)&\ge\mathrm{time}(M_{208})>D^{[256]}(4)\\
 &>B^{[255]}(H(2^{2048}))\\
 &\ge H\!\left(\mathrm{limitFunction}^{[255]}(n)\right).
\end{aligned}
$$

1. [Rows](Rows.lean)、[Return](Return.lean)、[Values](Values.lean)、[Prescription](Prescription.lean) 和 [Access](Access.lean) 证明包含所有生长指标的完整调用树良基。[Counting](Counting.lean) 与 [Estimates](Estimates.lean) 定义计数函数并估计子调用。
2. 从 [Worlds](Worlds.lean) 到 [Witness](Witness.lean) 利用保存行解释有限证明。在数值模式下给出见证的界，在序模式下给出可证良序的界。[Paths](Paths.lean)、[Embedding](Embedding.lean)、[UnionOrder](UnionOrder.lean) 和 [Segments](Segments.lean) 构造良序及其递增初始段。
3. [Obligations](Obligations.lean)、[Proxies](Proxies.lean)、[Mirrors](Mirrors.lean) 与 [Funding](Funding.lean) 通过线性放大根高度模拟层级的一步。[Diagonal](Diagonal.lean) 迭代比较，[Lower](Lower.lean) 证明反方向的数值估计。
4. 从 [Joint](Joint.lean) 到 [Accelerate](Accelerate.lean) 验证加速程序及起始指数塔。从 [Head](Head.lean) 到 [Driver](Driver.lean) 验证 [Program](Program.lean) 中的实际闭项及其续延。
5. [Binary](Binary.lean) 定义双向二色带和最大停机时间。每个打包动作先写入、移动，再进入目标状态。目标号不小于工作态数时均表示唯一的停机出口。[Window](Window.lean) 与 [Windows](Windows.lean) 允许局部窗口外有任意带内容。从 [Scans](Scans.lean) 到 [Encoding](Encoding.lean) 验证满足不变量的任意输入上的求值器。
6. [Printer](Printer.lean)、[Grammar](Grammar.lean)、[Rules](Rules.lean) 与 [Boot](Boot.lean) 对写入文法归纳，证明从全零带开始的初始化。内核直接归约核对写出的位串与程序编码。[verify.py](../verify.py) 的 Python 启动模拟是独立核验。

`SyntaxO`、`Quotient`、`Exchange`、`Swap`、`ExtCollection`、`Extensional`、`Language`、`Arithmetic` 和 `Calculus` 九个模块沿用[有限阶算术语法及证明变换](https://github.com/hzyhhzy/laver-table-results/tree/d736642700645d84b608f9cf264a91f80889d543/finite-order/lean)，除 Lean 标准库外，本目录已包含全部依赖源码。改编的写入和求值例程见[来源说明](../ATTRIBUTION.md)。
