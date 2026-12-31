# Binary candidates with 107, 108 and 112 states · [中文版](README.zh-CN.md)

[All results](../README.md) · [Machines and certificates](machines.md) · [Research notes](notes/README.md) · [Run the checks](verify.py)

All three machines start on a blank tape and use successively larger finite Laver tables. Moving from 107 to 108 states changes the row used in a scan. Moving from 108 to 112 changes which cell is copied. **The three entries are candidates. The ZFC + I1 comparison is open.**

| States and table | Row selected at a cell | Copy made after the scan | Evidence |
| --- | --- | --- | --- |
| [107 · KScan](kscan107/machine.tm) | $a+1$ | Last cell | [Compression certificate](kscan107/verify.py) and [comparison with OLS](notes/KScan.md) |
| [108 · Spool](spool108/machine.tm) | $a\star(a-2)$ | Last cell | [Compression certificate](spool108/verify.py) and [finite-width simulation](notes/Spool.md) |
| [112 · Sentinel](sentinel112/machine.tm) | $a\star(a-2)$ | Penultimate cell, just before the last | [Compression certificate](sentinel112/verify.py) and [fixed-input argument](notes/Sentinel.md) |

## What changes at 112 states?

Spool appends a copy of its updated last cell. Sentinel keeps one last cell permanently and inserts a copy of its neighbor immediately to the left. This lets the final cell accumulate the effects of all earlier reads. The [paper argument](notes/Sentinel.md) uses that history to compare a **single fixed start** with a scan in which new cells can continue to appear. Spool's [corresponding argument](notes/Spool.md) pays for the number of cells in advance.

## The open comparison

Put $t_0=1$ and $t_{i+1}=2^{t_i}$. We want a single blank-tape machine that halts and runs longer than **every** binary blank-tape machine whose halting has a ZFC + I1 proof of at most $t_{10}$ symbols in the chosen calculus. This includes machines with any number of states. The proof budget counts written symbols. It puts no bound on the time taken to find a proof.

The [research notes](notes/README.md) separate the fixed-input simulation from the missing uniform estimate. A result about OLS on all inputs does not give that estimate for one run. The proposed method only runs the scan on the tape. The discussion of proofs belongs to the mathematical analysis.

## Verification

Run `python -B verify.py` in this directory with Python 3.10 or later and assertions enabled. The [checker](verify.py) verifies the three tables, local rewrites and state identifications, reproduces three blank-tape checkpoints for each machine, and checks small scans. These finite checks do not decide whether the machines halt.
