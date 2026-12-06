"""Binary blank-tape LPrSS machines and their bounded-width prefix rule.

python -B machine.py 2            # print the 24-state machine
python -B machine.py 4            # print the 30-state machine
python -B machine.py --write      # regenerate the three tables in this directory
"""
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent

def phase(j):
    """P_j tests for j more unpaired closes."""
    assert j >= 1
    return 8 if j == 1 else 21 + 3*(j-2)


def table(d):
    """One row per state. Read 0 first. Start in state 0. H is the halt."""
    if d < 2:
        raise ValueError("d must be at least 2")
    top = phase(d)
    rows = [
        ("1R17", "1L2"),  # 0 starts the machine, then doubles as an auxiliary
        ("1L9", "0L10"),  # 1 S
        ("1L0", "1L16"),  # 2 B
        ("1L12", "1L14"), # 3 R
        ("0R19", "0R13"), # 4 K
        ("1R13", "1R11"), # 5 A
        ("0L2", "1R3"),   # 6 F
        ("0L18", "0L15"), # 7 T
        ("1R20", "1R19"), # 8 P_1
        ("0R11", f"0R{top+1}"),
        ("1R1", "1L1"),
        ("1L12", "0R5"),
        ("0L4", "1L3"),
        ("0L15", "1R5"),
        ("0R17", "0L3"),
        ("0L1", "1L7"),
        ("1L1", "0L2"),
        (f"1L{top}", "1R4"),
        ("1RH", "0L1"),
        ("1L16", "0R8"),
        ("1R6", "1R8"),
    ]
    for j in range(2, d+1):
        p = phase(j)
        assert p == len(rows)
        rows.extend([
            (f"1R{p+1}", f"1R{p+2}"),
            ("1R6", f"1R{p}"),
            (f"1R{phase(j-1)}", f"0R{p}"),
        ])
    assert len(rows) == 18+3*d
    return rows


def text(d):
    return "".join(f"{i} {a} {b}\n" for i,(a,b) in enumerate(table(d)))


def short24():
    def entry(c):
        return c[:2]+("Z" if c[2:] == "H" else chr(65+int(c[2:])))
    return "_".join(entry(a)+entry(b) for a,b in table(2))


def word(a, d):
    """O is a vertex. O at the far right is implicit."""
    if not a or a[0] != 0 or not all(0 <= v <= u+d for u,v in zip(a,a[1:])):
        raise ValueError("invalid sequence")
    return "".join("O"+"C"*(d+u-v) for u,v in zip(a,a[1:]))


def advance(a, h, d, *, limit=20000):
    """Independent arithmetic specification. The limit is a local test guard."""
    n = len(a)-1
    x = a[-1]
    if not (0 <= x <= d*n and (d+1)*n-x < h <= limit):
        raise ValueError("width outside the test range")
    if x == 0:
        return a[:-1], h
    i = n-1
    while a[i] >= x:
        i -= 1
    shift = x-a[i]-1
    assert 0 <= shift < d
    result = a[:-1]
    for j in range(1, h+2):
        for v in a[i:-1]:
            y = v+j*shift
            pos = (d+1)*len(result)-y
            if pos > h:
                return result, pos
            result.append(y)
    raise AssertionError("O positions must increase strictly")


if __name__ == "__main__":
    if sys.argv[1:] == ["--write"]:
        for d in (2,3,4):
            (HERE/f"lprss-{18+3*d}.tm").write_text(text(d), encoding="ascii", newline="\n")
        (HERE/"lprss-24.bbchallenge.txt").write_text(short24()+"\n", encoding="ascii", newline="\n")
    else:
        d = int(sys.argv[1]) if len(sys.argv)==2 else 4
        if not 2 <= d <= 1000:
            raise SystemExit("choose 2 <= d <= 1000 for printing")
        print(text(d), end="")
