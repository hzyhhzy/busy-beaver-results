"""Finite checks for the forest encoding of Dawn15. No large F value is evaluated."""
from functools import lru_cache
from itertools import product

try:
    from .dawn import wstep, RAW, sim, setbits, pairs
except ImportError:
    from dawn import wstep, RAW, sim, setbits, pairs

PAD, BLOCK, ANCHOR, LEAF, ROOT = '101', '101101', '110', '111', '000'

# Ordered tree = tuple of its children. A forest is a tuple of root trees.
@lru_cache(maxsize=None)
def forests(n, depth=0):
    if n == 0:
        return ((),)
    if depth > 3:
        return ()
    return tuple((tree,) + right for i in range(n)
                 for tree in forests(i, depth + 1)
                 for right in forests(n - 1 - i, depth))

def enc(forest, d=0):
    if d == 3:
        assert all(not x for x in forest)
        return LEAF * len(forest)
    start = (BLOCK, ANCHOR, '')[d]
    end = (ROOT, PAD, ANCHOR)[d]
    return ''.join(start + enc(x, d+1) + end for x in forest)

def last(forest, d=0):
    # Shortest prefix containing the rightmost leaf.
    s = enc(forest[:-1], d)
    tree = forest[-1]
    if not tree:
        return d, s + (PAD, '1', '11', LEAF)[d]
    k, rest = last(tree, d+1)
    return k, s + (BLOCK, ANCHOR, '')[d] + rest

def prune(forest, copies):
    if not forest[-1]:
        return forest[:-1]
    if not forest[-1][-1]:
        return forest[:-1] + (forest[-1][:-1],) * copies
    return forest[:-1] + (prune(forest[-1], copies),)

def check_step(f, copies):
    old = enc(f)
    k, s = last(f)
    assert old.startswith(s)
    new = prune(f, copies)
    target = enc(new)
    assert len(target) <= len(old) * copies
    if k == 0:
        assert s == target + PAD
    else:
        cut = (0, 0, 3, 6)[k]
        if cut:
            assert target.endswith((PAD + ROOT)[-cut:])
        head = target[:len(target)-cut]
        h = 2*(len(old)+len(target)+15)
        post, larger = wstep(s, h)
        assert larger > h
        assert post.startswith(head)
        if k == 1:
            assert post.startswith(head + PAD)
        else:
            # Use one extra column as a first-bit trigger.
            assert post.startswith(head + '1')
            more, _ = wstep(head + '1', h)
            assert more.startswith(head + ROOT + PAD)
        assert head.startswith(last(new)[1])
    return k

def check_width():
    for z in range(6, 512):
        for n in (2,3):
            if z < 3*n:
                continue
            w = '100'*(n-1)+'1'
            v, h = wstep(w, z)
            pattern = '100'*(n-1) + ROOT
            assert (v + '0'*z).startswith(pattern * (z//len(pattern)))
            assert h == z+n
            if n == 2:
                assert 6*(h+z//6) >= 7*z
        v, h = wstep(PAD, z)
        assert (v + '0'*z).startswith('100'*(z//3))
    j = 2048//9
    assert 6*7**j > (18*(j+1))**2 * 6**j
    assert 7*(j+1)**2 > 6*(j+2)**2

def main():
    tape=set()
    assert RAW[0]=='1' and sim(tape,0,'D',5044) == (36,'J')
    w,h = '1011011101111101111111',35
    assert tape==setbits(pairs(w,h),-13)
    # Non-normal forest P. Delete the left subtree to obtain a normal one.
    p = (((((),), ((), ())),),)
    assert enc(p) == BLOCK + ANCHOR + LEAF + ANCHOR + 2*LEAF + ANCHOR + PAD + ROOT
    first = last(p)[1]
    assert w == first + '1'
    for _ in range(4096):
        w, h = wstep(w, h)
    assert (len(w),h) == (1651,4306)
    assert w.startswith(first + ROOT + PAD)
    j = (h - len(first) - 3)//9
    assert j==475
    t = 10**12
    assert 6*7**j > 6**j * max(4096,64*(t+2)*(len(enc(p))//3+1))
    print('prefix',first,'width',h,'exponent',j)
    check_width()
    hits=[0]*4
    for n in range(1,9):
        for f, copies in product(forests(n), (2,4,7,13)):
            hits[check_step(f,copies)] += 1
    assert all(hits)
    print('checked by depth',hits,'total',sum(hits))

if __name__=='__main__':
    main()
