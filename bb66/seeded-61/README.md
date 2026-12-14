# A 61-state BMS interpreter on a specified seed · [中文版](README.zh-CN.md)

Let $S$ consist of ten runs of 27 ones with a single zero between adjacent runs. All other cells are zero. Start in state 0 on the rightmost 1. The 61-state binary machine halts and satisfies

$$
\mathrm{time}(M_{61},S)>F_{B_8}(7)=F_{\lim(\mathrm{BMS})}(7).
$$

The seed occupies 279 cells and contains 270 ones. On an all-zero tape the same state 0 halts in one move. The 66-state machine generates $S$ from a blank tape. The [new 65-state machine](../../bb64-65/README.md) reaches the same configuration after the first copy and proves $BB(65)>F_{\lim(\mathrm{BMS})}(7)$. [61-state table](BMS-61-seeded-x7.tm) · [66-state blank-tape result and hierarchy conventions](../README.md)

## Sharing the two scans

Start at `next_field` in the reference program. The tape encodes an empty slot as three ones and a slot in column $j$ with a parent in column $p$ as $22(j-p)+5$ ones. The seed represents $B_{10}$. In the field loop the threshold printer returns through `route1/0` and `template_or_data/1`, a copy source is reached through `source_or_boot/1`, and the original scan for the active workspace ends in `home_mode/1`. The other inputs at these four controls serve blank-tape startup. Starting at the field entry lets us omit them. [Named reference program](../reference-kernel.txt) · [Field and workspace construction](../../bb68/README.md)

Two pairs of states scan right to the first consecutive zeros at positions $x,x+1$. One locates the active workspace during copying. Its first bit at $x+2$ is 1. The other scan starts at `length_test/0` during cleanup. The retained fields, copied fields and three nonempty work fields all use single-zero separators. The work fields have widths $d+2,d+17,1$ from the data outward, where $d$ is the span. Thus the first double zero is already outside the last field, and $x+2$ contains 0.

Both callers can now enter `locate_active`. On 1 at $x+2$ the original copy path continues. On 0 the machine takes two steps left via `back_extra`, entering `exterior_blank` at $x$ with exactly the tape and head position of the old cleanup scan. This costs two extra moves per cleanup. The program also uses the 66-state machine's two-extra-move replacement at `E10/0`. Each call therefore reaches the same field configuration and computes the same fundamental-sequence step. [Proof of the E10 replacement](../README.md)

The state map and three head-relative bit flips implement this modified loop in 61 physical states. For each named move from $q$ to $t$ in direction $d$, the checker verifies $E_q\mathbin{\triangle}(d+E_t)\subseteq\{0\}$ and checks the resulting physical read bit, write bit, direction and destination. The masks at field entry and halt are empty. This proves the correspondence by induction and covers all 122 table entries. [Certificate](certificate.json) · [Checker](check61.py)

## Halting and the running-time bound

A positive cut copies the ordinary short BM4 block and can retain part of the next seam column. That prefix is obtainable by ordinary fundamental-sequence steps, so BM4 well-foundedness gives halting. Every step retains the prefix obtained by deleting the last slot. When an extra part of a seam is present, the terminating run eventually exposes the ordinary $[1]$ prefix. Its successor deletions therefore contribute to the running time. [Hunter's well-ordering proof](https://arxiv.org/abs/2307.04606) · [Seam and prefix lemmas](../../bb68/lemmas/canonical-covers.zh-CN.md)

After seven positive cuts and thirteen empty-slot deletions, the run from $S$ reaches a 15-column matrix. The column map $(2,3,5,7,8,9,10,11,12,13,14)$ covers all 19 parent edges of $\Sigma(W(B_8)Z^7)$. The fixed-index forest bound gives at least $e_{F_{B_8}(7)}$ ordinary successor deletions, where $e_0=1$ and $e_{n+1}=2^{e_n}$. Even allowing for the single deletion that the implicit root may omit, the remaining time exceeds $F_{B_8}(7)$. This bound applies after the forest is reached, independently of the cost of writing $S$. [Fixed-index forest comparison](../../bb68/lemmas/fixed-index.md)

Run the following from this directory. The replay starts on $S$, checks the full data tape at each field boundary, and verifies the 19 edges at move 24,634,234. [Binary replay](replay61.cjs)

~~~sh
python -B check61.py
node replay61.cjs
~~~
