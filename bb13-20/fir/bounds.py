"""Check the additional postorder convention and the blank-start prefix.

If the last child of a depth-1 vertex has children, its return can be
omitted. If the depth-1 vertex is also last its own return is optional.
"""
from itertools import product
from collections import Counter
from fractions import Fraction
from compare import forests, post, psi, hydra, last_depth, worm
from verify import digits_next, BOREAL, parse, play, encode

if not __debug__:
    raise RuntimeError("Run without -O")


def variants(f):
    a = tuple(post(f))
    cuts = []
    i = 0
    for tree in f:
        for idx,sub in enumerate(tree):
            i += 1+sum(len(c)+1 for c in sub)
            if sub and sub[-1]:
                assert a[i-3:i]==(3,2,1)
                cuts.append(i-2)
                if idx+1==len(tree): cuts.append(i-1)
        i += 1
    assert i == len(a)
    for bits in product((0,1),repeat=len(cuts)):
        skip = {x for x,z in zip(cuts,bits) if z}
        yield tuple(x for i,x in enumerate(a) if i not in skip),skip


def permitted(f, w, tail):
    # A deterministic parser for a prefix ending at the last leaf.
    a = tuple(post(f))
    cuts = set()
    i = 0
    for tree in f:
        for idx,sub in enumerate(tree):
            i += 1+sum(len(c)+1 for c in sub)
            if sub and sub[-1]:
                cuts.add(i-2)
                if idx+1==len(tree): cuts.add(i-1)
        i += 1
    if not a:
        return ()
    if tail:
        a = a[:-tail]
    j = 0
    for i,x in enumerate(a):
        if i in cuts and w[j]<x:
            continue
        assert w[j]==x, (a,i,j,w[:j+4])
        j += 1
    return tuple(w[:j])


def test(f, t, stats):
    old = psi(f)
    k = last_depth(f)
    m = len(tuple(post(old)))
    nxt = psi(hydra(f,t)[0])
    mp = len(tuple(post(nxt)))
    n = 2*(m+mp+10)
    for a,skip in variants(old):
        if not skip:
            continue
        stats[k] += 1
        if k==0:
            assert a[-4:]==(1,1,1,0)
            assert permitted(nxt,a,0)==a[:-4]
            continue
        last = len(tuple(post(old)))-k-1
        head = a[:last+1-sum(x<last for x in skip)]
        assert head[-1]==k
        y = worm(head,n)
        if k==1:
            z = permitted(nxt,y,0)
            # The whole last tree, including its possible omitted returns,
            # is copied again after the chosen roots.
            r = len(z)-1
            while r>0 and z[r-1]: r-=1
            s = z[r:-1]
            assert y[len(z):len(z)+len(s)]==s,(f,t,k,skip,y[:50],z,s,n)
            assert len(s)>=3 or max(s)>=2
        else:
            depth = last_depth(nxt)
            z = permitted(nxt,y,depth)
            j = len(z)
            assert y[j]>0
            a = y[:j+1]
            while a[-1]>1:
                a = worm(a,len(a))
            u = worm(a,j+4)
            assert u[:j]==z and u[j]==0 and all(u[j+1:])


def rank(a):
    # Cantor normal form as nested tuples with repeated exponents.
    items = []
    i = 0
    while i<len(a):
        j = i
        while j<len(a) and a[j]>0:
            j += 1
        items.append(rank(tuple(x-1 for x in a[i:j])))
        i = max(i+1,j)
    return tuple(sorted(items,reverse=True))


def check_ranks():
    def beta(j):
        return ((((),)*j,),)
    for j in (4,9):
        d = [3]*j+[1]
        assert rank(d+d)==(beta(j)*2+((),()),)
        # The full word after the first step has two complete copies
        # of the positive part followed by the third (truncated) copy.
        w,h=digits_next(d+d,71 if j==4 else 144)
        assert rank(w)<rank(d+d)
    assert rank([3]*5)==(beta(5),)
    assert rank([3,2])==(((((),),()),),)
    n = 0
    for length in range(1,7):
        for a in product(range(4),repeat=length):
            if not a[-1]:continue
            for spare in (0,1,2,14):
                w,h = digits_next(list(a),len(encode(a))+spare)
                assert rank(w)<rank(a)
                n+=1
    print("Column rank decreases",n)


def seed():
    a,h = [3]*9+[1]+[3]*9+[1],144
    b,g,k = play(parse(BOREAL),"000",a,h,5)
    for _ in range(5):
        a,h = digits_next(a,h)
    assert (a,h)==(b,g) and 51720+k==363886
    for _ in range(19):
        a,h = digits_next(a,h)
    assert h==3549
    d = [3]*9
    w = (d+[1]+d+[0])*2
    assert a[:43]==w+[3]*3 and a[100:104]==[0,3,3,3]
    sub = (((),)*9,)
    f = ((sub,sub),)*2
    assert psi(f)==f and len(tuple(post(f)))==46
    assert tuple(w) in {v for v,_ in variants(f)}
    assert a[:100].count(0)==2
    hp = 6*Fraction(7,6)**((h-303)//9)//1
    assert hp>3028544102
    assert (hp-120)//9>15*20_000_010 and 7**15>10*6**15
    assert 10**10>64*3*(46+10)
    # Recover all four leading roots from their run lengths.
    assert a[255:259]==[0,2,2,2]
    parts = ''.join(map(str,a[:255])).split('0')
    groups = [[[len(t) for t in u.split('2')] for u in v.split('1')]
              for v in parts]
    assert groups==[[[9],[9]],[[9],[9]],[[7,7,7,2]]+[[7]]*4+[[1]],
                    [[6]*9]+[[6]]*9+[[3,3,2]]+[[3]]*3+[[1]]*3]
    all4=tuple(tuple(tuple(((),)*j for j in y) for y in g) for g in groups)
    for tree in groups:
        assert tree==sorted(tree,reverse=True)
        assert all(j>0 for g in tree for j in g)
        assert all(g==sorted(g,reverse=True) for g in tree)
    assert psi(all4)==all4 and all4[:2]==f
    m=len(tuple(post(all4)))
    assert m==256+sum(map(len,groups))+4
    assert tuple(a[:256])==permitted(all4,tuple(a[:256]),0)
    z = h-3*256
    hp = 6*Fraction(7,6)**(z//9)//1
    assert hp==2915474493264591376883 and hp>=64*(10**16+2)*(m+10)
    print("Round 24, width",h,"bound after column 256",hp,"forest size",m)
    print("First 43 columns","".join(map(str,a[:43])))


if __name__=="__main__":
    seed()
    check_ranks()
    counts = Counter()
    for n in range(1,11):
        for f in forests(n,4):
            for t in (3,5):
                test(f,t,counts)
    print("Steps with omitted returns",sum(counts.values()),dict(counts))
