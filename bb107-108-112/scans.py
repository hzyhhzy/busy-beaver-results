"""Dyadic scans, independent of the tape encodings.

The run starts at a trailing-zero position. No function here attempts
the unbounded search over orders. The table builder is for small tests.
"""
from enum import Enum


class Scan(Enum):
    KSCAN = 107
    SPOOL = 108
    SENTINEL = 112


def trial(star, order, position, rule, *, rounds):
    """Use residues modulo 2**order. Return None if the test budget expires."""
    m = 1 << order
    if not 0 <= position < order or not isinstance(rule, Scan):
        raise ValueError("invalid initial position or rule")
    cells = [3 % m, 3 % m]
    x = 1 << position
    for _ in range(rounds):
        if x == 0 or x % 2:
            break
        for i in range(len(cells)):
            a = cells[i]
            r = (a + 1) % m if rule is Scan.KSCAN else star(a, (a - 2) % m)
            for j in range(i, len(cells)):
                cells[j] = star(r, cells[j])
            x = star(r, x)
        if rule is Scan.SENTINEL:
            cells.insert(-1, cells[-2])
        else:
            cells.append(cells[-1])
        x //= 2
    return False if x == 0 else (True if x % 2 else None)


def pilot(star, order):
    """The blank-tape pilot at a power-of-two width. None means retry."""
    if order < 3:
        raise ValueError("widths start at 8")
    b = star(6, (1 << order) - 4)
    return (b & -b).bit_length() - 2 if b else None


def table(order):
    if not 1 <= order <= 9:
        raise ValueError("demo limited to orders 1 through 9")
    m = 1 << order
    a = [list(range(m))] + [[0] * m for _ in range(1, m)]
    for r in range(m - 1, 0, -1):
        for j in range(1, m):
            a[r][j] = a[a[r][j - 1]][(r + 1) % m]
    return lambda i, j: a[i][j]


def check():
    if not __debug__:
        raise SystemExit("Assertions must be enabled")
    tests = 0
    for s in range(1, 10):
        star = table(s)
        for pos in range(s):
            verdicts = {r: trial(star, s, pos, r, rounds=4*s + 8) for r in Scan}
            assert None not in verdicts.values()
            assert not verdicts[Scan.SPOOL] or verdicts[Scan.KSCAN]
            tests += len(verdicts)
        if s >= 3:
            p = pilot(star, s)
            if p is not None:
                for rule in Scan:
                    assert trial(star, s, p, rule, rounds=4*s + 8) is False
    print(tests, "dyadic scans checked through order 9")


if __name__ == "__main__":
    check()
