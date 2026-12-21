"""Finite inputs for q16-q17.zh-CN.md and four-huge.zh-CN.md."""
from array import array


def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    n = 20
    size = 1 << n
    mask = size - 1
    offsets = array('I', [0]) * size
    periods = array('I', [0]) * size
    entries = array('I')

    def product(a, b):
        if not a:
            return b & mask
        return entries[offsets[a] + ((b - 1) & (periods[a] - 1))]

    # The nonzero values in row a exceed a, so their rows are ready.
    for a in range(mask, 0, -1):
        offsets[a] = len(entries)
        x = (a + 1) & mask
        while x:
            assert x > a
            entries.append(x)
            x = product(x, a + 1)
        entries.append(0)
        p = len(entries) - offsets[a]
        assert p & (p - 1) == 0
        periods[a] = p

    def f(a, i):
        x = product(a, 1 << i)
        return (x & -x).bit_length() - 1 if x else n

    for a, i, expected in [
        (1, 0, 1), (1, 1, 2), (1, 2, 4), (2, 1, 2), (2, 2, 4),
        (3, 0, 2), (3, 1, 3), (3, 2, 4), (4, 2, 3), (5, 1, 3),
        (6, 1, 3), (6, 2, 20), (14, 2, 8), (14, 4, 16),
    ]:
        assert f(a, i) == expected

    # Lower comparison via the strict supremum at gamma_8.
    assert product(1, 3) % (1 << 16) == 14
    assert product(3840, 15) == 3855
    assert product(3855, 256) == 0
    assert product(3840, 32768) == 524288

    # The 4-huge proof uses a second comparison below gamma_16.
    assert product(1, 16) == 0
    assert product(14, 3) % (1 << 16) == 255
    assert f(255, 7) == 15

    # Upper comparison via (j applied to J_2) applied to j.
    assert product(1, 2) == 12
    assert product(12, 1) == 13
    assert product(13, 4) == 983040
    assert f(13, 2) == 16
    print("A_20 checks passed for the q(16), q(17) interval.")


if __name__ == '__main__':
    main()
