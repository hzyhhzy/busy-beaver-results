# Two-symbol Busy Beaver, 7–14 states · [中文](README.zh-CN.md)

Start on a two-way blank tape and count the transition into Z. The new 10–14 state machines exceed the actual runtimes of the [Champions](https://wiki.bbchallenge.org/wiki/Champions#2-Symbol_TMs) tables checked on 2026-12-27 at 21:37 UTC. Rows 7–9 retain the reference machines.

| States | Machine | Listed bound | Bound here | Proof |
|---:|---|---|---|---|
| 7 | [G12](champions.tsv) | $f_{\omega+1}(30)$ | unchanged | — |
| 8 | [U166](champions.tsv) | $f_{\omega+1}^{5}(273)$ | unchanged | — |
| 9 | [G97875](champions.tsv) | $f_{\omega+1}^{6}(538)$ | unchanged | — |
| 10 | [X-0RD](machines/X-0RD.txt) | $f_{\omega+1}^{8}(362)$ | $f_{\omega+1}^{8}(362)$ | [Coq](checks/wikiten/WikiTen.v) · [checks](checks/wikiten/checked.txt) |
| 11 | [Ember-G](machines/Ember-G.txt) · [Ember-J](machines/Ember-J.txt) | $f_{\omega+2}^{2}(f_\omega(729))$ | $f_{\omega+2}^{2}(f_{\omega+1}(f_\omega(5)))$ | [Coq](coq/Wiki/First.v) · [checks](checks/champions/checked.txt) |
| 12 | [Thread12](machines/Thread12.txt) | $f_{\omega+2}^{8}(f_3(6))$ | $f_{\omega\cdot2+1}(6)$ | [Coq](coq/Thread/Results.v) · [checks](checks/thread/checked.txt) |
| 13 | [Cord13](machines/Cord13.txt) | $f_{\omega+3}(21)$ | $f_{\omega\cdot2+2}(4)$ | [Coq](coq/Cord/Results.v) · [checks](checks/cord/checked.txt) |
| 14 | [Chime14](machines/Chime14.txt) | $f_{\omega+4}(8)$ | $f_{\omega\cdot3}(100)$ | [Coq](coq/Valve/Results.v) · [checks](checks/valve/checked.txt) |

The [Wiki hierarchy](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy) uses $f_{\alpha+1}(x)=f_\alpha^x(x)$. All bounds are strict. See [champions.tsv](champions.tsv) for the exact reference and candidate tables.

- **10 states** retain the same headline bound as B19027. X-0RD exceeds $f_{\omega+1}^6(f_\omega^{568}(f_{\omega+1}^2(362)))$. The joint theorem also compares actual runtimes. See [variants](record10.tsv).
- **11 states** use a three-phase scan to distinguish ordinary returns from the final halt. Both Ember tables merge at step 5. The inner input increases from $f_\omega(729)$ to $f_{\omega+1}(f_\omega(5))$. The final number of ones exceeds C4-D's entire runtime by the [direct comparison](coq/Eleven/Results.v).
- **12 and 13 states** use six and four iterations respectively. Lowering the starts to 6 and 4 gives the successor indices in the table. Thread12 also outlasts [Stack13](../bb13-20/records/stack13.txt) and [Delay14](../bb13-20/records/delay14.txt).
- **14 states** use 100 as a conservative argument. Chime14 runs longest and [Bell14](machines/Bell14.txt) leaves one more one.

## Verification

Run these commands here. The first uses Python 3.11 to check seven tables and five source manifests. The second requires coqc and coqchk from Coq 8.20.1 on PATH and a fresh working directory. Omit --states 11 to rebuild all five groups. The ten-state proof takes the longest.

~~~sh
python -B verify.py
python -B verify.py --coq --states 11 --work ../build-bb11
~~~

States 11–14 share the [Coq sources](coq). The 11-state manifest uses its own [Firm.v](checks/champions/Firm.v). The 770 ten-state sources in [sources.zip](checks/wikiten/sources.zip) include proofs adapted from the projects below.

[Jeff Ketchersid et al.](https://github.com/jeff8765/busy-beaver/tree/77e4b45a9d9aaec135c190803044fd4b80aee64c) · [BusyCoq](https://github.com/meithecatte/busycoq/tree/bd2e36f6aa204eb011742d2ca6c8741102b2e59e) · [Credits](checks/wikiten/CREDITS.md) · [BusyCoq license](checks/wikiten/BusyCoq/LICENSE) · [LibTactics license](checks/wikiten/BusyCoq/LICENSE-LibTactics)
