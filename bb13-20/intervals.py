"""Check ordinal arithmetic behind the blank-tape time intervals. Python 3.9+."""
from itertools import groupby
from pathlib import Path

from cap import verify as cap
from parity import verify as parity


# An ordinal is the tuple of the exponents of its CNF, in decreasing order.
# Duplicates are coefficients. Comparison of tuples is the ordinal order.
def finite(n):
    return ((),) * n


def w(a):
    return (a,)


def towers(n, a=finite(1)):
    for _ in range(n):
        a = w(a)
    return a


def norm(a):
    return max([0] + [max(len(list(g)), norm(b)) for b, g in groupby(a)])


def fs(a, n):
    # Positive limit ordinals only.
    d = a[-1]
    assert d
    if not d[-1]:
        return a[:-1] + w(d[:-1]) * (n + 1)
    return a[:-1] + w(fs(d, n))


def rank(levels):
    stack = [[]]
    for d in levels:
        assert 0 <= d < len(stack)
        while len(stack) > d + 1:
            sub = tuple(sorted(stack.pop(), reverse=True))
            stack[-1].append(sub)
        stack.append([])
    while len(stack) > 1:
        sub = tuple(sorted(stack.pop(), reverse=True))
        stack[-1].append(sub)
    return tuple(sorted(stack[0], reverse=True))


def budget_rank(r):
    return tuple((e if e and e[0] else finite(2) + e) for e in r)


def compare(a, b, x):
    """Sufficient hypotheses for the pointwise comparison at x."""
    assert a < b and norm(a) <= x, (a, b, x, norm(a))


def forest_upper(mod, tag, rounds, steps, h, x, height, leading):
    table = (Path(mod.__file__).parent / (tag + ".txt")).read_text(encoding="ascii").strip()
    assert mod.STANDARD == table
    t, a, width = mod.replay(rounds)
    assert (t.steps, width) == (steps, h)
    mod.certify(a, width)
    assert steps + 32 * h + 100 <= 10**6
    rho = rank(a)
    assert rho[0] == leading
    compare(budget_rank(rho), w(leading + finite(1)), 10**6)
    compare(towers(1), leading + finite(1), x)
    compare(leading + finite(2), fs(towers(height), x), x)
    print(tag, "leading norm", norm(leading), "upper height", height, "at", x)


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    omega = towers(1)
    b = lambda j: towers(2, finite(j))
    for name, j, c, k in (("Dawn15", 2, 1, 1), ("Ice16", 4, 2, 2),
                          ("Fir16", 5, 1, 1), ("Boreal16", 9, 2, 2)):
        assert fs(towers(3), j-1) == b(j)
        upper = b(j) * c + finite(k)
        compare(omega, upper, j)
        compare(upper + finite(1), fs(towers(3), j), j)
        print(name, "height-3 interval", j-1, j)
    # At x=2, F_omega(2) = F_3(2) > F_2(F_2(2)) > 10^6.
    f2 = lambda n: (n+1) * (2**(n+1)) - 1
    assert f2(f2(2)) > 10**6

    a = w(w(w(finite(3)) + finite(1)) + omega + finite(1))
    assert rank([int(c) for c in "01234443232"]) == w(a)
    compare(fs(towers(4), 2), a, 10**11)
    big = w(w(w(finite(3)) + finite(1)) + omega + finite(2)) + omega + finite(1)
    forest_upper(cap, "cap19", 140, 120048, 135, 3, 4, big)

    p = w(omega + finite(2))
    for _ in range(5):
        p = w(p + finite(1))
    assert rank([int(c) for c in "0123456787765432"]) == w(p)
    low = towers(8)
    for _ in range(3):
        low = fs(low, 1)
    assert low == towers(6, omega + finite(2))
    compare(low, p, 10**7)
    forest_upper(parity, "parity20", 100, 55743, 149, 2, 8, p)
    compare(omega + finite(1), towers(3), 1)
    compare(towers(3) + finite(1), towers(4), 1)
    # Section 7. A pure finite tower has recursive coefficient norm 1.
    for k in (4, 7):
        compare(omega + finite(1), towers(k), 1)
        compare(towers(k) + finite(1), towers(k+1), 1)
    compare(finite(3), finite(8), 7)
    assert f2(7) == 2047 and f2(f2(7)) > 10**10
    for n in (13, 14):
        assert fs(towers(3), n-1) == b(n)
    for k, u, v, height, x in ((5, 1, 2, 4, 10**10),
                                (5, 6, 7, 5, 6),
                                (8, 1, 2, 7, 10**7)):
        assert v == u+1 and x >= 4
        if height == k:
            assert x == min(u, v)
        else:
            assert height == k-1 and x <= 10**10 and v < 4
        print("height", k, "F input", u, "f input", v,
              "displayed height and input", height, x)
    compare(towers(5) + finite(1), towers(8), 1)
    # F_{omega+1}(1) = F_omega(7) >= F_1(7) = 15
    assert f2(1) == 7 and 2*f2(1)+1 > 13
    print("All interval checks passed.")


if __name__ == "__main__":
    main()
