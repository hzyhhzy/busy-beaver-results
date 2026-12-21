"""Check the finite identities used in triple-criterion.zh-CN.md.

This tests general lemmas at small widths. It never substitutes a small value
for an unknown Laver threshold.
"""
from three_blocks import build


def cell(rows, a, b):
    row = rows[a]
    return row[(b - 1) % len(row)]


def translated(row, G):
    return [((x - 1) // G, (-x) % G) for x in row]


def check(limit=12):
    previous = {}
    for n in range(1, limit + 1):
        G = 1 << n
        R, Q, T = (build(b * G) for b in (1, 2, 3))
        for a in range(1, G):
            p = len(R[a])
            assert p & (p - 1) == 0
            assert p >= a & -a
            assert (p == a & -a) == (a + p == G)
            j = 1
            while j < p:
                value = R[a][j - 1]
                assert R[a][p - j - 1] == G - (value & -value)
                j *= 2
            if len(Q[a]) == 2*p:
                assert Q[a][:p] == R[a]
            else:
                assert len(Q[a]) == p
            assert all((v - 1) % G + 1 == R[a][i % p] for i, v in enumerate(T[a]))
            block = T[a][p - 1] // G
            assert block in (1, 2, 3)
            tail = {1: Q[a], 2: R[a], 3: []}[block]
            assert T[a][p:] == [block*G + x for x in tail]
            assert T[G + a] == [G + x for x in Q[a]]
            assert T[2*G + a] == [2*G + x for x in R[a]]

        for d in range(n + 1):
            A = 1 << d
            if d < n:
                L = G - A
                if (n-d) % 2 == 0:
                    assert T[L][:A] == list(range(L+1, G+1))
                    assert len(T[L]) == 3*A
                    assert len(Q[L]) == 2*A
                elif A > 1:
                    B = A // 2
                    assert all(x <= L+B or x > G for x in T[L])
                    for a in range(L+1, L+B):
                        assert all(L < x <= L+B or x > 2*G for x in T[a])
                    assert all(cell(T, L+B, b) > 2*G for b in range(L+1, L+B+1))
            for blocks, tab in enumerate((R, Q, T), 1):
                parity = n % 2 if blocks == 3 else 0
                for u in range(1, A):
                    for h in range(1, blocks+1):
                        a = h*G - A + u
                        key = (blocks, d, parity, h, u)
                        assert (3*A if blocks == 3 else A) % len(tab[a]) == 0
                        row = translated(tab[a], G)
                        assert previous.setdefault(key, row) == row
        if G >= 16:
            for b in (1, 2, 3):
                v = cell(T, b*G - 8, 6)
                assert cell(T, v, 6) == (2*G if b == 2 else 3*G)
    print('Triple-width pivot, translation and parity checks through order', limit)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    check()
