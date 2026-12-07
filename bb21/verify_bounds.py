"""Finite checks for the sharp bounds on the two-restart machine, using integer arithmetic."""

from verify import advance, letters
from fractions import Fraction as Q

C = 1041085287814087404966045055143033553195779649923552243322804140671351994850497358444076394203825


def log_bounds(q, n=128):
    """Bounds on log((q+1)/(q-1)); no floats or decimal rounding."""
    z = Q(1, q)
    lo = 2 * sum(z ** (2 * k + 1) / (2 * k + 1) for k in range(n))
    return lo, lo + 2 * z ** (2 * n + 1) / ((2 * n + 1) * (1 - z * z))


def tower6(c):
    assert c % 6 == 0 and 10**96 < C < 10**97
    a = (c + 6) // 6
    lo, hi = log_bounds(5)
    x, y = log_bounds(3)
    v, w = log_bounds(9)
    # ln(10)=3ln(2)+ln(5/4).
    assert (100 * C + 80) * (3 * y + w) < 100 * a * lo
    assert 100 * a * hi < (100 * C + 81) * (3 * x + v)
    assert 6**100 < 10**80 and 10**81 * 2**100 < 13**100
    assert (4 + 9) // 4 * 6 == 18 and (18 + 9) // 4 * 6 == 36
    assert Q(4, 9) * (36 + 30) < 30
    print("Six tens: exact maximal integer at the top =", C)


def G3(x):
    assert 3 <= x <= 10000
    m, r = divmod(x, 6)
    y = (1, 4, 4, 12, 12, 12)[r]
    for _ in range(m):
        y = 6 * ((y + 9) // 4)
    return y


def g(x):
    return G3(x + 8)


def star(i, z):
    if i == 0:
        return z
    if i == 1:
        return 2 * (z // 2) + 2
    if i == 2:
        return 6 * ((z + 3) // 4)
    if i == 3:
        return G3(z)
    assert i == 4 and 8 <= z <= 31
    m, r = divmod(z, 8)
    y = (1, 4, 4, 12, 12, 18, 18, 18)[r]
    for _ in range(m):
        y = g(y)
    return y


def small():
    hits = 0
    for i, limit in enumerate((16, 40, 80, 38, 15)):
        for z in range(max(1, 2 * i), limit + 1):
            a, h = [0] + [1] * i, z
            for _ in range(100000):
                if not a:
                    break
                assert h < 1000
                a, h = advance(a, h)
            assert not a and h == star(i, z), (i, z, h)
            hits += 1
    print("Star formulas on", hits, "complete small descents")


def prefix():
    # Independently reconstruct the checkpoint, then wait for the first J3.
    a, h = [0] + [1] * 6 + [0, 1], 17
    for _ in range(600):
        a, h = advance(a, h)
    assert a == [0] + [1] * 4 + [0, 1, 1, 1] * 8 + [0, 1] * 2 + [0] * 7 and h == 136
    for _ in range(1000):
        if len(a) == 37:
            break
        a, h = advance(a, h)
    assert a == [0] + [1] * 4 + [0, 1, 1, 1] * 8 and h == 140
    b = g(66)
    assert b == 3270
    c = g(b)
    assert (
        c
        == 35473150458361680245231510664473333535681256636912014692444813322501957327556706231356068799762698
    )
    assert 354 * 10**95 < c < 355 * 10**95
    assert 3**35 > 2**35 * 10**6 and 3**5 < 2**5 * 10
    assert [g(i) for i in (1, 4, 12, 18, 30, 66, 108)] == [
        30,
        30,
        66,
        108,
        270,
        3270,
        56190,
    ]
    assert 3**3 < 4 * 2**3 and 2**200 > 48 * 201
    for A in range(10002, 10026, 6):
        m, r = divmod(A + 10, 8)
        M = (A + 12) // 8
        assert m - M + 10 == (9 if r == 6 else 10)
        assert 24 * M < 4 * A and 9 * (M - 10 - 6) > A + 8
    tower6(c)
    print("Exact G3 seed, h =", h, " g(66) =", b, " g(g(66)) =", c)


def combs():
    for d in range(6, 151):
        a = [i // 2 for i in range(2 * d)] + [d]
        assert letters(a) == "131" * d
        p = a[:-1]
        h = 3 * d + 2
        a, h = advance(a, h)
        assert (a, h) == (p + [d - 1], 3 * d + 3)
        # At each fixed-prefix checkpoint only the very first step must
        # be computed. The forced wait is proved in the text.
        for e in range(d - 1, 1, -1):
            assert h - (4 * d - e) >= 2
            w, k = advance(p + [e], h)
            assert w[: len(p) + 2] == p + [e - 1, e] and k > h
            h += 2
        assert h == 5 * d - 1
        if d >= 9:
            w, k = advance(p + [1], h)
            assert w[: len(p) + 4] == p + [0, 1, 1, 2]
    # 6 (5/4)^floor((d-1)/6) > 32(d+2)(2d+3)+2048+2 for d>=1000.
    # Check the first group of residues, then compare factors every six.
    for d in range(1000, 1006):
        k = (d - 1) // 6
        assert 6 * 5**k > (32 * (d + 2) * (2 * d + 3) + 2050) * 4**k
    assert 5 * 1000**2 > 4 * 1006**2
    print("Comb prefixes for 145 heights, including both end residues")


if __name__ == "__main__":
    small()
    prefix()
    combs()
