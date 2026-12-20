# 建议更新 Champions 的 25 个多色下界

[构造总览](README.zh-CN.md) · [English](README.md) · [全部新旧转移串与公式](records.tsv) · [MediaWiki 草稿](records.mediawiki) · [有限核验](catalog.py)

对照 [Champions 第 13111 版](https://wiki.bbchallenge.org/w/index.php?title=Champions&oldid=13111)（2026 年 12 月 19 日）。共 **13 格换表、3 格补行、2 格各改一条转移、7 格保留原表**。本页比较的是已列下界。除明确列出的[运行时间比较](bounds.zh-CN.md)外，不能由此判定旧机实际停机更早。所有建议均待独立复核。

每行都是从双向全零带、A 态、头在第 0 格出发，停机步计入总步数。用 [Wiki 的快速增长层级](https://wiki.bbchallenge.org/wiki/Fast-Growing_Hierarchy)，函数上标表示迭代次数。例如 $f_{\omega^2}^{23}(10^{24})$ 是从 $10^{24}$ 开始连续应用 23 次 $f_{\omega^2}$。$\omega\uparrow\uparrow 5$ 即 $\omega^{\omega^{\omega^{\omega^\omega}}}$。旧值栏只列原不等式的右端，每格的新结论均可独立引用。

## 13 格换表

| 新下界 | 第 13111 版右端与原署名 | 转移表 | 证明 |
|---|---|---|---|
| $BB(10,3)>f_{\omega^{\omega^2}}(10^{24})$ | $f_{\omega^2}(f_{\omega}(119))$ · ctpoyo and GPT 6.3 Astra | [Deep10x3](Deep10x3.txt) | [列机](columns.zh-CN.md) |
| $BB(13,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega+1}}}}}}}}}}(10^{24})$ | $f_{\omega^2}(f_{\omega\cdot 2}(17))$ · ctpoyo and GPT 6.3 Astra | [Tri13x3](Tri13x3.txt) | [森林机](forest.zh-CN.md) |
| $BB(6,4)>f_{\omega^{11}}(10^{24})$ | $f_{\omega\cdot 2}^{4}(12)$ · ctpoyo and GPT 6.3 Astra | [Column6x4](Column6x4.txt) | [列机](columns.zh-CN.md) |
| $BB(7,4)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | $f_{\omega^2+1}^{2}(f_{\omega^2}(241))$ · ctpoyo and GPT 6.3 Astra | [Carry7x4](Carry7x4.txt) | [森林机](forest.zh-CN.md) |
| $BB(8,4)>f_{\omega\uparrow\uparrow 59}(10^{24})$ | $f_{\varepsilon_0}(10)$ · roromachine14 | [Carry8x4](Carry8x4.txt) | [森林机](forest.zh-CN.md) |
| $BB(5,5)>f_{\omega^{12}+\omega}(10^{24})$ | $f_{\omega^2}^{2}(16)$ · ctpoyo and GPT 6.3 Astra | [Column5x5](Column5x5.txt) | [列机](columns.zh-CN.md) |
| $BB(4,6)>f_{\omega^{18}+\omega^3+1}(10^{24})$ | $f_{\omega^2}^{2}(f_{\omega\cdot 2}(36))$ · ctpoyo and GPT 6.3 Astra | [Gap4x6](Gap4x6.txt) | [列机](columns.zh-CN.md) |
| $BB(3,7)>f_{\omega^2}^{23}(10^{24})$ | $f_{\omega+2}^{5}(f_{\omega}^{3}(124))$ · ctpoyo and GPT 6.3 Astra | [Tail3x7](Tail3x7.txt) | [列机](columns.zh-CN.md) |
| $BB(4,7)>f_{\omega\uparrow\uparrow 5}(10^{24})$ | $f_{\omega^2+1}^{5}(f_{\omega\cdot 5}(8))$ · ctpoyo and GPT 6.3 Astra | [Forest4x7](Forest4x7.txt) | [森林机](forest.zh-CN.md) |
| $BB(3,8)>f_{\omega^{12}+\omega^6}(10^{24})$ | $f_{\omega+3}(f_{\omega+1}(32))$ · ctpoyo and GPT 6.3 Astra | [Swing3x8](Swing3x8.txt) | [列机](columns.zh-CN.md) |
| $BB(4,8)>f_{\omega\uparrow\uparrow 13}(10^{24})$ | $f_{\omega^2+2}(f_{\omega\cdot 11}(20))$ · ctpoyo and GPT 6.3 Astra | [Forest4x8](Forest4x8.txt) | [森林机](forest.zh-CN.md) |
| $BB(3,9)>f_{\omega^{\omega^2}+1}(f_{\omega^{\omega^2}}(10^{24}))$ | $f_{\omega+4}(7)$ · ctpoyo and GPT 6.3 Astra | [Join3x9](Join3x9.txt) | [列机](columns.zh-CN.md) |
| $BB(4,9)>f_{\omega\uparrow\uparrow 20}(10^{24})$ | $f_{\omega^2+2}^{18}(f_{\omega^2+1}(f_{\omega\cdot 9}(22)))$ · ctpoyo and GPT 6.3 Astra | [Forest4x9](Forest4x9.txt) | [森林机](forest.zh-CN.md) |

## 3 格补行

第 13111 版在 10×3 和 13×3 之间、2×10 之后以省略号跳过。这里只主张该版没有相应的单列数值。

| 新下界 | 转移表 | 证明 |
|---|---|---|
| $BB(11,3)>f_{\omega^{\omega^4+2}+\omega^{\omega^3+1}+1}(10^{24})$ | [Column11x3](Column11x3.txt) | [列机](columns.zh-CN.md) |
| $BB(12,3)>f_{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^{\omega^2+1}}}}}}}}(10^{24})$ | [Tri12x3](Tri12x3.txt) | [森林机](forest.zh-CN.md) |
| $BB(3,10)>f_{\omega\uparrow\uparrow 23}(10^{24})$ | [Long3x10](Long3x10.txt) | [森林机](forest.zh-CN.md) |

12×3 的转移来自原仓库 [Tri12](../multicolor/tri/README.zh-CN.md)，本次保留了树的旁支。为方便比较，12×3 和 13×3 还分别满足较短的 $BB(12,3)>f_{\omega\uparrow\uparrow 8}(10^{24})$ 和 $BB(13,3)>f_{\omega\uparrow\uparrow 10}(10^{24})$。13×3 使用单独的 13 态表，实际步数也超过 Tri12。

## 2 格各改动一条转移

| 新下界 | 第 13111 版右端与原署名 | 转移表 | 证明 |
|---|---|---|---|
| $BB(9,3)>f_{\omega^2}(f_4(10^{24}))$ | $f_{\omega^2}(f_4(119))$ · ctpoyo and GPT 6.3 Astra | [Return9x3](Return9x3.txt) | [递推](nine.zh-CN.md) |
| $BB(4,5)>f_{\omega+5}^{14}(f_{\omega+4}^{13}(10^{24}))$ | $f_{\omega+6}(14)$ · ctpoyo and GPT 6.3 Astra | [Delay4x5](Delay4x5.txt) | [递推](four-five.zh-CN.md) |

**9×3。** [Wiki 原表](Wiki9x3.txt) 和改表都满足上面的新下界。把 H 读 0 的动作从 1LA 改成 0RD，每次多走两步，且后续计算对齐。已证明 $f_{\omega^2}(f_4(10^{24}))<T(\mathrm{Wiki9x3})<T(\mathrm{Return9x3})$。引用时保留原作者和单边改动说明。

**4×5。** [Wiki 原表](Wiki4x5.txt) 和改表分别在第 74、78 步到达同一配置。A4 从 2LC 改为 4LC，后续再也不会用到它。停机带相同，改表实际多走四步。表中的提高来自对原表递推的估计。

## 7 格只更新下界与证明

| 新下界 | 第 13111 版右端与原署名 | 转移表 | 证明 |
|---|---|---|---|
| $BB(7,3)>f_{\omega+2}(f_{\omega+1}(f_{\omega}(f_5^4(10^{24}))))$ | $f_{\omega+2}(16)$ · ctpoyo and GPT 6.3 Astra | [Wiki7x3](Wiki7x3.txt) | [递推](seven.zh-CN.md) |
| $BB(8,3)>f_{\omega\cdot 2+1}(f_7(10^{24}))$ | $f_{\omega\cdot 2+1}(16)$ · ctpoyo and GPT 6.3 Astra | [Wiki8x3](Wiki8x3.txt) | [递推](eight.zh-CN.md) |
| $BB(5,4)>f_{\omega\cdot 2}(f_{\omega+1}(f_8^4(10^{24})))$ | $f_{\omega\cdot 2}(f_{\omega+1}(f_{\omega}(8)))$ · ctpoyo and GPT 6.3 Astra | [Wiki5x4](Wiki5x4.txt) | [递推](five-four.zh-CN.md) |
| $BB(3,6)>f_{\omega+1}^{(2\uparrow\uparrow 65537)+1}(2^{(2\uparrow\uparrow 65537)-1}-3)$ | $f_{\omega+2}(2\uparrow\uparrow 65537)$ · ctpoyo and GPT 6.3 Astra | [Wiki3x6](Wiki3x6.txt) | [递推](three-six.zh-CN.md) |
| $BB(2,8)>f_{\omega}(3\cdot(2\uparrow^5 4)/2+2)$ | $f_{\omega}(2\uparrow^5 4)$ · ctpoyo and GPT Astra | [Wiki2x8](Wiki2x8.txt) | [递推](two-eight.zh-CN.md) |
| $BB(2,9)>f_{\omega+1}(3\uparrow^4 6)$ | $f_{\omega+1}(3\uparrow^4 3)$ · ctpoyo and GPT Astra | [Wiki2x9](Wiki2x9.txt) | [递推](two-state.zh-CN.md) |
| $BB(2,10)>f_{\omega+1}^{2}(3\uparrow^4 6)$ | $f_{\omega+1}^{2}(3\uparrow^4 3)$ · ctpoyo and GPT 6.3 Astra | [Wiki2x10](Wiki2x10.txt) | [递推](two-state.zh-CN.md) |

这七张表与第 13111 版逐字相同。保留原机器、发现者和原发现链接，只改运行时间及证明链接。3×6 若要缩短显示，可写较弱的 $BB(3,6)>f_{\omega+2}((2\uparrow\uparrow 65537)+1)$。

[换起点与启动前缀](starts.zh-CN.md)单列另两张转移串。7×3 从 F 开始多一步，改后的 9×3 从 G 开始再多两步。两者的增长率沿用上表，不重复计数。

## 构造来源

* **原仓库的机器。** [Tri12](../multicolor/tri/tri12.txt) 直接用于 12×3。[Quad7](../multicolor/quad/quad7.txt) 已给出 $BB(7,4)>f_{\omega\uparrow\uparrow 9}(10^{24})$，也超过第 13111 版。本次 7×4 直接列 Carry7x4。两次提高只算同一格。
* **沿用原仓库的方法，重新构造转移表。** [固定列法](../bb13-20/records/columns.zh-CN.md) 用于 10×3、11×3、6×4、5×5、4×6、3×7、3×8、3×9。其中 4×6 通过奇偶恢复变长编码，3×7 用双格端标，3×8 交替扫描，3×9 合并定位与清尾。沿用[森林法](../multicolor/README.zh-CN.md)的有 13×3、7×4、8×4、4×7、4×8、4×9、3×10。7×4、8×4 使用移动分隔零。3×10 的队列清尾还参考了 ctpoyo 与 GPT 6.3 Astra 的 5×6 表。上述 15 张都是本次构造的表。
* **基于他人已有转移。** 9×3 和 4×5 各改一条边，另七格保持整张表。旧值栏的署名指该版 Wiki 的机器发现者。新下界的论证详见各行证明。

## 同格的其他结果

以下保留用于复现、比较和研究输入层级，不再单独向同一格推荐第二张表。

| 机器 | 这张表的空带下界 | 取舍 |
|---|---|---|
| [Column10x3](Column10x3.txt) | $f_{\omega^{11}+13}(10^{24})$ | 采用三列的 Deep10x3 |
| [Quad7](Quad7x4.txt) | $f_{\omega\uparrow\uparrow 9}(10^{24})$ | 原仓库的机器 |
| [Forest7x4](Forest7x4.txt) | $f_{\omega\uparrow\uparrow 11}(10^{24})$ | Carry7x4 运行更久 |
| [Forest8x4](Forest8x4.txt) | $f_{\omega\uparrow\uparrow 15}(10^{24})$ | 同下 |
| [Long8x4](Long8x4.txt) | $f_{\omega\uparrow\uparrow 35}(10^{24})$ | Carry8x4 运行更久 |
| [Forest6x5](Forest6x5.txt) | $f_{\omega\uparrow\uparrow 27}(10^{24})$ | Wiki 已列 $f_{\varphi(\omega,0)}(13)$ |
| [Column4x6](Column4x6.txt) | $f_{\omega^{10}+\omega^6}(10^{24})$ | Gap4x6 运行更久 |
| [Forest5x6](Forest5x6.txt) | $f_{\omega\uparrow\uparrow 8}(10^{24})$ | Wiki 已列 $f_{\varphi(\omega,0)}^2(14)$ |
| [Swing3x7](Swing3x7.txt) | $f_{\omega+2}(10^{24})$ | 这张表的时间上界低于 Wiki 旧下界，采用 Tail3x7 |
| [Column3x8](Column3x8.txt) | $f_{\omega^3+\omega+1}(10^{24})$ | Swing3x8 运行更久 |
| [Forest3x9](Forest3x9.txt) | $f_{\omega+1}(10^{24})$ | 同一控制器可读任意层数的输入 |
| [Column3x9](Column3x9.txt) | $f_{\omega^{22}}(10^{24})$ | Join3x9 运行更久 |
| [Forest3x10](Forest3x10.txt) | $f_{\omega\uparrow\uparrow 3}(10^{24})$ | Long3x10 运行更久 |

[同格时间比较与上界](bounds.zh-CN.md)采用实际运行的下降序数。[预置输入](README.zh-CN.md)的任意高度结果不计入空白带。二色方面，[13 至 20 态](../bb13-20/README.zh-CN.md)已经列入第 13111 版，本表范围为 3 至 10 色。

## 复核和引用

[records.tsv](records.tsv) 同时保留新旧串、两边的完整 TeX、原署名与证明文件。缺行的三个原始字段均写为短横线。运行 `python -B catalog.py` 可核对分类、公式、历史原件、署名和链接。[ordinals.py](ordinals.py) 从树和栏串重新计算下标。[MediaWiki 草稿](records.mediawiki) 只给候选行，转移串使用证明中的状态名。发布前应核对[当前页面](https://wiki.bbchallenge.org/wiki/Champions)，保留尚有效的原始发现链接。
