"""All binary headers of the three-column machine, not only sorted rows.
Use ordinary lexicographic comparison of nested tuples of decreasing exponents.
Python 3.9 or later, no dependencies. Run without -O.
"""
from collections import Counter
from itertools import groupby, product
from random import Random
from functools import lru_cache
from verify import bitstep, pairs, marks, local, parse, BOREAL

if not __debug__:
    raise RuntimeError("assertions must be enabled")


def gaps(s):
    assert s.startswith("000")
    idx = [i for i, x in enumerate(s) if x == "0"]
    return tuple((i % 3, j-i-1) for i, j in zip(idx, idx[1:]+[len(s)]))


def desc(seq):
    return tuple(sorted(seq, reverse=True))


def window(p):
    seen = set()
    for j in range(len(p)-1, -1, -1):
        seen.add(p[j][0])
        if len(seen) == 3:
            return p[j:]
    raise ValueError(p)


@lru_cache(maxsize=65536)
def rank(u):
    assert len({c for c, g in u}) == 3 and len({c for c, g in u[1:]}) == 2
    by_color = [[], [], []]
    runs = []
    prev = ()
    for c, v in groupby(u, lambda p: p[0]):
        ds = [g for _, g in v]
        by_color[c].append(desc(ds))
        runs.append(desc(prev+tuple(ds)))
        prev = (ds[-1],)
    main = desc(d for col in by_color for d in max(col))
    a = by_color[u[-1][0]]
    last_strict = len(a) == 1 or a[-1] > max(a[:-1])
    return (main, () if last_strict else desc(runs))


def ordinal(s):
    p = gaps("000"+s)
    return desc(rank(window(p[:j])) for j in range(3, len(p)+1))


counts = Counter()


def verify_loop(p):
    c, h = p[-1]
    assert h
    x = (c+h) % 3
    b = max(i for i, (y, _) in enumerate(p) if y == x)
    q = p[:-1]+((c, h-1),)
    loop = q[b:]
    assert (loop[-1][0]+loop[-1][1]+1) % 3 == loop[0][0]
    old = rank(window(p))
    kind = len({j for j, _ in loop}) - 1
    for extra in range(1+2*len(loop)):
        nxt = q + (loop*2)[:extra]
        u = window(nxt)
        a = rank(u)
        assert a < old, (p, nxt, old, a)
        counts['loop', kind] += 1
        if kind == 2 and u[0][0] != x:
            assert len(list(groupby(u, lambda v: v[0]))) <= 4
            if a[0] == old[0]:
                assert not a[1] and old[1]
                counts['seam'] += 1
    return loop


def check(s, h, global_rank=True):
    p = gaps("000"+s)
    block = verify_loop(p)
    x = "".join("0"+"1"*j for _, j in block)
    t, k = bitstep(s, h)
    expected = (s[:-1]+x*(1+(h-len(s)+1)//len(x)))[:h].rstrip("0")
    assert expected == t and k == h+1+x.count("1")
    if global_rank:
        assert ordinal(t) < ordinal(s)
    counts['headers'] += 1


def raw_check(t, s, h):
    u, k = bitstep(s, h)
    a = marks(pairs("000"+s, h-len(s)))
    goal = marks(pairs("000"+u, k-len(u)))
    q, p = "J", 2*len(s)+5
    for i in range(1, 512*(h+8)**2):
        w, d, q = t[q, int(p in a)]
        (a.add if w else a.discard)(p)
        p += d
        assert p >= 0 and q != 'Z'
        if q == "J" and p == 2*len(u)+5 and a == goal:
            counts["transitions"] += i
            counts["raw"] += 1
            return
    raise ValueError(s, h)


def main():
    rng = Random(73172)
    tab = parse(BOREAL)
    local(tab)
    for n in range(1, 14):
        for w in product("01", repeat=n-1):
            s = "".join(w)+"1"
            h = rng.randrange(n, 4*n+5)
            check(s, h)
            if n < 9:
                for v in (n, h):
                    raw_check(tab, s, v)
    for _ in range(2400):
        n = rng.randrange(9, 76)
        s = "".join(rng.choices("01", weights=(rng.randrange(1, 9), rng.randrange(1, 9)), k=n-1))+"1"
        check(s, rng.randrange(n, 3*n+10))
    # A game on arbitrary finite weighted edges. It need not come from a
    # periodic input. Only the target of the shortened last edge matters.
    for _ in range(40000):
        q = tuple((rng.randrange(3), rng.randrange(7)) for _ in range(rng.randrange(2, 19)))
        p = ((0,0), (1,0), (2,0))+q+((rng.randrange(3),rng.randrange(1,7)),)
        verify_loop(p)
    print(counts)


if __name__ == "__main__":
    main()
