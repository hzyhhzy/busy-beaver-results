# What the three scans can simulate · [中文版](README.zh-CN.md)

[Tables and verification](../README.md) · [Physical tape and scan rules](../machines.md) · [Open comparison](Transfer.md)

The three machines are experiments in obtaining a long computation from **one blank tape**. A theorem about all inputs of a numerical function has a different quantifier. It may use a different starting position or a different table for each proof. The intended Busy Beaver comparison requires one halting computation that covers them all.

The notes below are paper arguments. They give finite comparisons and a conditional reduction of the I1 problem. In particular there is no claim here that a machine in this folder realizes the proposed uniform comparison.

## The three candidates

| Candidate | Partial result | Limitation |
| --- | --- | --- |
| [107 · KScan](KScan.md) | For the same order, position and copy schedule, a winning OLS scan implies success of the simpler row rule no later. The comparison even allows a mixture of the two reads. | This implication gives an upper comparison for KScan. It does not transfer OLS's reflection strength to KScan. |
| [108 · Spool](Spool.md) | One successful ordinary OLS trial at position 3 supplies room for $k$ fresh columns at each position through $c_h$ if $k\ge1$, $h\ge2$ and $2(k+h)+6\le c_4$. | The number of columns must fit the initial allowance. |
| [112 · Sentinel](Sentinel.md) | From a successful position-3 trial, the two-scan argument gives a growing mark-1 schedule through $c_{u+1}$ and the one-row stream through $c_{u-1}$, for $u\ge2$, $2u+6\le c_4$. | The simulation can introduce new columns while running. The range of starting positions remains finite. |

Here $c_i=f_1^i(0)$ is evaluated in the successful finite table and $f_1$ is the action of row 1 on trailing-zero counts. The [width calculation](Widths.md) relates a winning physical trial to the mathematical position-3 scan. The [position orders](Orders.md) explain the copy rule under additional limit hypotheses. An order embedding does not fix the size of a finite realization.

## The I1 argument and where it stops

1. [Transfer](Transfer.md) states the target with the quantifiers in order and gives a sufficient condition involving a single finite certificate.
2. [Finite interface](Finite-interface.md) explains how a successful stream could answer a bounded sequence of requests made while interpreting a proof. The same table has to serve every allowed proof code.
3. [Ground clauses](Ground-bridge.md) replace the individual codes with two names satisfying a generic proof check and the denial of every named halting witness. This separates the logical argument from the size of its instances.
4. [Extraction](Extraction.md) estimates how a derivation of the fixed reflection sentence could produce a finite list of instances. Its input is a derivation of bounded cost. Such a derivation has not been supplied.

Even granting the interpretation lemmas, compactness yields only some finite list. We need the size of one such list to fit the successful stream. The tests of the literal tables verify local operations and early checkpoints. They do not supply a halting proof for a numbered machine.

## Reading prerequisites

The finite algebra, schedule comparisons and the model interpretation use the [BLTY and OLS notes](https://github.com/hzyhhzy/laver-table-results/tree/c5eee1352919ab6f750a8565411b2ae262a7f794/blty) and [Zhiqiu Cao's work on Yarn totality and arithmetical reflection](https://github.com/ZhiqiuCao/AI-for-googology/blob/main/googology-related-en/09_Yarn_Function_Totality_and_Uniform_Arithmetical_Reflection.pdf). The fixed-input arguments here depend on the hypotheses stated in the individual notes.
