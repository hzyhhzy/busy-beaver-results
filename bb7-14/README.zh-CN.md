# 二符号 Busy Beaver，7 至 14 态 · [English](README.md)

从双向全零带启动，进入 Z 的一步计入总步数。与 2026-12-27 21:37 UTC 核对的 [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) 相比，十至十四态的新表都超过了旧机的实际步数。七至九态列出公榜原表。

| 态数 | 机表 | 公榜下界 | 本次下界 | 证明 |
|---:|---|---|---|---|
| 7 | [G12](champions.tsv) | $f_{\omega+1}(30)$ | 同公榜 | — |
| 8 | [U166](champions.tsv) | $f_{\omega+1}^{5}(273)$ | 同公榜 | — |
| 9 | [G97875](champions.tsv) | $f_{\omega+1}^{6}(538)$ | 同公榜 | — |
| 10 | [X-0RD](machines/X-0RD.txt) | $f_{\omega+1}^{8}(362)$ | $f_{\omega+1}^{8}(362)$ | [Coq](checks/wikiten/WikiTen.v) · [核验](checks/wikiten/checked.txt) |
| 11 | [Ember-G](machines/Ember-G.txt) · [Ember-J](machines/Ember-J.txt) | $f_{\omega+2}^{2}(f_\omega(729))$ | $f_{\omega+2}^{2}(f_{\omega+1}(f_\omega(5)))$ | [Coq](coq/Wiki/First.v) · [核验](checks/champions/checked.txt) |
| 12 | [Thread12](machines/Thread12.txt) | $f_{\omega+2}^{8}(f_3(6))$ | $f_{\omega\cdot2+1}(6)$ | [Coq](coq/Thread/Results.v) · [核验](checks/thread/checked.txt) |
| 13 | [Cord13](machines/Cord13.txt) | $f_{\omega+3}(21)$ | $f_{\omega\cdot2+2}(4)$ | [Coq](coq/Cord/Results.v) · [核验](checks/cord/checked.txt) |
| 14 | [Chime14](machines/Chime14.txt) | $f_{\omega+4}(8)$ | $f_{\omega\cdot3}(100)$ | [Coq](coq/Valve/Results.v) · [核验](checks/valve/checked.txt) |

采用 [Wiki 的快增层级](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy)，$f_{\alpha+1}(x)=f_\alpha^x(x)$。表中均为严格下界。机表与对照表见 [champions.tsv](champions.tsv)。

- **10 态**沿用 B19027 的主阶。X-0RD 的更强下界为 $f_{\omega+1}^6(f_\omega^{568}(f_{\omega+1}^2(362)))$。与旧机实际步数的比较见联合定理。[十态变体](record10.tsv)另列。
- **11 态**的两张 Ember 在第 5 步合流。三相扫描区分普通返回和最终停机。内层从 $f_\omega(729)$ 换成 $f_{\omega+1}(f_\omega(5))$。两机的末带 1 数均超过 C4-D 的总步数，详见[直接比较](coq/Eleven/Results.v)。
- **12、13 态**分别把六次、四次迭代的起点降到 6、4，得到表中的后继层写法。Thread12 的运行时间还超过了旧 [Stack13](../bb13-20/records/stack13.txt) 和 [Delay14](../bb13-20/records/delay14.txt)。
- **14 态**取证明允许的参数 100。Chime14 步数最长，[Bell14](machines/Bell14.txt) 停机时多一个 1。

## 复核

在本目录运行下列命令。第一行只需 Python 3.11，检查七张机表和五组源码的 SHA-256 清单。第二行需要 PATH 中有 Coq 8.20.1 的 coqc 和 coqchk，使用一个新的工作目录。去掉 --states 11 可重编全部证明，十态耗时最长。

~~~sh
python -B verify.py
python -B verify.py --coq --states 11 --work ../build-bb11
~~~

十一至十四态共用 [Coq 源码](coq)，十一态使用清单指定的 [Firm.v](checks/champions/Firm.v)。十态的 770 份源码收在 [sources.zip](checks/wikiten/sources.zip)，含改编自以下项目的证明。

[Jeff Ketchersid et al.](https://github.com/jeff8765/busy-beaver/tree/77e4b45a9d9aaec135c190803044fd4b80aee64c) · [BusyCoq](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e) · [Credits](checks/wikiten/CREDITS.md) · [BusyCoq license](checks/wikiten/BusyCoq/LICENSE) · [LibTactics license](checks/wikiten/BusyCoq/LICENSE-LibTactics)
