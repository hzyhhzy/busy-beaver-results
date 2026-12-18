"""Finite checks for the 15-state comparison. No external package required."""
from collections import Counter
from pathlib import Path

W = '1LG1LA_0LI1RC_0LD1LG_0RK1LD_0RM1RL_1RB1RF_1LH0LA_1RF1LE_1LJ1LI_0LK1RI_1RL1RE_0RL0RF_0LG0RN_1LM1RO_1RZ1RM'
refs = Path(__file__).resolve().parents[1] / "records/wiki.txt"
assert W == dict(row.split() for row in refs.read_text(encoding="ascii").splitlines())["15"]
V = Path(__file__).with_name("delay15.txt").read_text(encoding="ascii").strip()
assert W.replace("1LH0LA_1RF1LE", "0RH0LA_1RF1LN") == V

def rules(code):
    table = {}
    for j, row in enumerate(code.split("_")):
        assert len(row) == 6
        for i in (0, 1):
            w, direction, q = row[3*i:3*i+3]
            assert direction in "LR" and q in "ABCDEFGHIJKLMNOZ"
            table[chr(65+j), i] = int(w), 1 if direction == "R" else -1, q
    assert len(table) == 30
    return table

# leftmost index is 0. The next head may be immediately outside the window.
common = [
    ("1", "F", 0, 1, "1", "F", 1),
    ("1", "D", 0, 1, "1", "D", -1),
    ("1", "A", 0, 1, "1", "A", -1),
    ("1", "I", 0, 1, "1", "I", -1),
    ("010", "F", 0, 3, "110", "D", 1),
    ("011", "F", 0, 4, "101", "A", 0),
    ("00", "F", 0, 2, "10", "I", 0),
    ("0111", "D", 0, 4, "0110", "F", 4),
    ("10", "A", 1, 2, "01", "A", -1),
    ("10", "I", 1, 4, "11", "I", -1),
    ("0100", "A", 3, 4, "0111", "M", 1),
    ("000", "I", 2, 5, "100", "F", 3),
    ("100", "I", 2, 4, "101", "M", 2),
    ("111", "M", 0, 3, "011", "M", 3),
    ("0110", "M", 3, 3, "0100", "A", 0),
    ("01110", "M", 3, 5, "01001", "A", 0),
    ("110", "M", 0, 3, "011", "Z", 3),
]

def windows(code):
    tab = rules(code)
    rows = common + [("0000", "A", 3, 3 if code == W else 7, "0111", "F", 2)]
    for word, q, p, cost, target, last, end in rows:
        a = list(map(int, word))
        for _ in range(cost):
            assert 0 <= p < len(word)
            a[p], move, q = tab[q, a[p]]
            p += move
        assert (a, q, p) == (list(map(int, target)), last, end), (word, a, q, p)
    return len(rows)

def configuration(tab, steps):
    marks = set()
    p = 0
    q = "A"
    for _ in range(steps):
        w, move, q = tab[q, int(p in marks)]
        (marks.add if w else marks.discard)(p)
        p += move
    return q, p, marks

def boot(code):
    t = 807 if code == W else 859
    q, p, marks = configuration(rules(code), t)
    assert q == "F" and p == -1
    assert {i-p for i in marks} == {-44, 1, 2} | set(range(-41, 0))
    return t

def residues(verbose=False):
    # All inner arguments met on the boot diagonal are multiples of four.
    R = range(0, 36, 4)
    f = {x:(x+4)%36 for x in R}
    y = 4
    seq = []
    for m in range(15):
        seq.append(y % 9)
        path = [y]
        while f[path[-1]] not in path:
            path.append(f[path[-1]])
        assert f[path[-1]] == y and 36 % len(path) == 0
        if verbose:
            print("level", m, "y mod 36", y, "cycle", path)
        y = f[y]
        # G_(m+1)(x) = G_m^(x-m)(y_m), only for x >= m+2
        f = {x:path[(x-m)%len(path)] for x in R}
    assert seq == [4,8,0,1,2,3,4,2,3,4,2,3,4,2,3]
    assert (seq[14]+2*14+1+4)%9 == 0
    return seq

def sync(n):
    # Supplementary regression. No claim that n spans the full computation.
    a, b = rules(W), rules(V)
    p = -1
    mem = {-45,0,1} | set(range(-42,-1))
    q = "F"
    seen = Counter()
    while n > 0:
        if q == "A" and p not in mem and p-1 not in mem:
            assert p-3 not in mem
            kind = "outer" if p-2 in mem else "inner"
            steps = 4 if kind == "outer" else 3
            q1, p1 = q, p
            tape = set(mem)
            for _ in range(steps + 4*(kind == "inner")):
                val, move, q1 = b[q1, int(p1 in tape)]
                (tape.add if val else tape.discard)(p1)
                p1 += move
            for _ in range(steps):
                val, move, q = a[q, int(p in mem)]
                (mem.add if val else mem.discard)(p)
                p += move
            assert (p1, q1, tape) == (p, q, mem)
            seen[kind] += 1
        else:
            key = q, int(p in mem)
            assert a[key] == b[key]
            val, move, q = a[key]
            (mem.add if val else mem.discard)(p)
            p += move
            steps = 1
        n -= steps
    return seen

if __name__ == "__main__":
    import sys
    if not __debug__:
        raise SystemExit("Run without -O or -OO.")
    for name, code in [("W2", W), ("delay15", V)]:
        print(name, "windows", windows(code), "O(41;2) at", boot(code))
    print("residues mod 9", residues("--verbose" in sys.argv))
    print("turns in the next 1,000,000 W2 steps", dict(sync(1_000_000)))
