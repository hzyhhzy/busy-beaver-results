"""Check arbitrary-width projections and both stopping criteria on small tables."""
from argparse import ArgumentParser


def rows(width):
    table = [None] * (width + 1)
    table[width] = range(1, width + 1)
    for a in range(width - 1, 0, -1):
        row = [a + 1]
        while row[-1] != width:
            previous = table[row[-1]]
            x = previous[a % len(previous)]
            assert row[-1] < x <= width
            row.append(x)
        table[a] = row
    return table


def entry(table, a, b):
    row = table[a]
    return row[(b - 1) % len(row)]


def main(bound, dense):
    assert bound >= 816
    assert 16 <= dense <= bound
    powers = {1 << n: rows(1 << n) for n in range(bound.bit_length())}
    cells = half = shifted = 0
    # Several reach their thresholds within the test. The last two do not.
    tests = [(1, 4), (2, 4), (3, 4), (4, 4), (6, 4), (5, 4)]
    starts = {}
    for a, b in tests:
        starts[a] = next((m for m in powers if m > max(a, b)
                          and entry(powers[m], a, b) < m), None)
    for n in range(2, bound + 1):
        table = powers[n] if n in powers else rows(n)
        d = n & -n
        small = powers[d]
        if n <= dense:
            for a in range(1, n + 1):
                for b in range(1, n + 1):
                    projected = entry(small, (a-1) % d + 1, (b-1) % d + 1)
                    assert (entry(table, a, b) - projected) % d == 0
                    cells += 1
        if n < 8 or n % 2:
            continue
        s = n // 2
        for a, b in tests:
            x = entry(table, a, b)
            y = entry(small, (a-1) % d + 1, (b-1) % d + 1)
            assert (x - y) % d == 0
            if x == s:
                assert y == d // 2
                if starts[a] is not None:
                    assert d == starts[a]
            if n == starts[a]:
                assert x == s
            half += 1
            if n % 16:
                continue
            z = entry(table, s + a, s + b)
            r = entry(table, z, s)
            f = entry(powers[d // 2], a, b)
            assert (z - d // 2 - f) % d == 0
            assert r % d == (d // 2 if f == d // 2 else 0)
            if n == d:
                assert r == (s if f == s else n)
            if n == 816 and a == 5:
                assert (s, z, r) == (408, 480, 488)
            shifted += 1
        if n == 144:
            assert entry(table, 5, 4) == 96
    print("Checked", cells, "projection cells,", half, "half-width tests and",
          shifted, "shifted tests through width", bound)


if __name__ == "__main__":
    parser = ArgumentParser()
    parser.add_argument("--bound", type=int, default=2048)
    parser.add_argument("--dense", type=int, default=128)
    args = parser.parse_args()
    main(args.bound, args.dense)
