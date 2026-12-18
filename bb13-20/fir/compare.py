"""Finite independent checks of the postorder comparison in Section 5.
An ordered forest is a tuple of trees, a tree is the tuple of its children.
The independent 0/1 cut rule is applied to the last selected leaf.
"""
from collections import Counter
from functools import lru_cache
from itertools import chain
from sys import argv

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


@lru_cache(None)
def forests(n, levels):
    if not n:
        return ((),)
    if not levels:
        return ()
    return tuple((first,) + rest for size in range(1, n + 1)
                 for first in forests(size - 1, levels - 1)
                 for rest in forests(n - size, levels))


def hydra(f, t):
    q, v = f[:-1], f[-1]
    if not v:
        return q, t+1
    if not v[-1]:
        return q+(v[:-1],)*(t+1), t
    children, s = hydra(v, t)
    assert s == t
    return q+(children,), t


def psi(f):
    return tuple(v if any(v) else v+((),)*3 for v in f)


def post(f, d=0):
    for v in f:
        yield from post(v, d+1)
        yield d


def last_depth(f):
    n = 0
    while f[-1]:
        n += 1
        f = f[-1]
    return n


def worm(a, n):
    # Full digit prefix after the bit operation. Choose width 3*n.
    s = "000"+"".join("111000"[3-i:6-i] for i in a)
    r = s.rindex("1")
    l = r - 3
    while s[l] == "1":
        l -= 3
    block = s[l:r]
    grown = s[3:r] + block*((3*n)//len(block)+1)
    lookup = {"000":0, "100":1, "110":2, "111":3}
    return tuple(lookup[grown[3*i:3*i+3]] for i in range(n))


def run(f, t, stats):
    old, copy = psi(f), hydra(f, t)
    nxt, t1 = copy
    new = psi(nxt)
    a = tuple(post(old))
    w = tuple(post(new))
    m, m1 = len(a), len(w)
    h = max(4096, 64*(t+2)*(m+10))
    n = 2*(m+m1+10)
    assert 3*n <= h and 64*(t1+2)*(m1+10) <= h*h
    assert m1 <= (t+1)*m+3
    k = last_depth(f)
    stats[k] += 1
    if not k:
        assert a == w + (1,1,1,0)
        return
    assert last_depth(old) == k
    assert a[-k-1:] == tuple(range(k,-1,-1))
    y = worm(a[:-k], n)
    if k == 1:
        assert y[:m1] == w
        u = tuple(post(new[-1:]))[:-1]
        assert y[m1:m1+len(u)] == u and 0 not in u
        assert len(u) >= 3 or max(u) >= 2
        return
    # The target need only reach its last leaf. Verify the extra 3 leaves
    # of an outer star, when required, are actually available.
    depth = last_depth(new)
    z = w[:-depth]
    assert y[:len(z)] == z
    a1 = y[:len(z)+1]
    assert a1[-1] > 0
    while a1[-1] > 1:
        a2 = worm(a1, len(a1))
        assert a2 == a1[:-1] + (a1[-1]-1,)
        a1 = a2
    out = worm(a1, len(a1)+3)
    assert out[:len(z)] == z and out[len(z)] == 0 and min(out[-3:]) > 0
    assert len(z)+1 <= h//6


if __name__ == "__main__":
    nmax = int(argv[1]) if len(argv)>1 else 9
    stats = Counter()
    for f in chain.from_iterable(forests(n, 4) for n in range(1, nmax+1)):
        for t in (3,4,7,12):
            run(f, t, stats)
    # The initial large numeral and its 4-leaf restriction.
    for n in (4,5,9):
        v = ((),)*n
        f = (((v,),),)
        assert psi(f) == f and tuple(post(f)) == (3,)*n+(2,1,0)
        run(f, 3, Counter())
    print("Ordered forest steps", sum(stats.values()), "by depth", dict(stats))
    print("Initial forms P4, P5, P9 verified")
