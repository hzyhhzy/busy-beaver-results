"""The initial Dawn15 run, a two-track ordinal, and a stronger second tree.
Run as python worm/dawn_bounds.py (no dependencies).
"""
from collections import Counter
from itertools import product
from functools import lru_cache
from dawn import wstep, sim, pairs, setbits, roundtrip
from dawn_compare import prune, PAD, BLOCK, ANCHOR, LEAF, ROOT

if not __debug__:
    raise RuntimeError('Assertions required')


def plus(a, b):
    """Ordinal addition. Repeat exponents instead of storing coefficients."""
    if not b:
        return a
    i = len(a)
    while i and a[i-1]<b[0]:
        i -= 1
    return a[:i]+b


def natural(a, b):
    return tuple(sorted(a+b,reverse=True))


@lru_cache(None)
def inner(y):
    if not y:
        return ()
    pref = ()
    v = ()
    for ones in y.split('0'):
        j,odd = divmod(len(ones),2)
        if odd:
            pref = natural(pref,(j,0) if j else (0,))
            k = pref
        else:
            k = plus(pref,(j,)) if j else ()
            pref = (j,) if j else ()
        v = plus(v,(k,))
    return v


def groups(w):
    out=[]
    run=[]
    for i in range(0,len(w)+3,3):
        d = w[i:i+3].ljust(3,'0')
        if d[0]=='1':
            run.append(d[1:])
            continue
        assert d=='000'
        if run:
            y = ''.join(run).rstrip('0')
            t = len(run)-(len(y)+1)//2
            out.append((y, t))
            run=[]
    return out


def rank(w):
    return tuple(sorted((inner(y)+((),)*t for y,t in groups(w)),reverse=True))


def check():
    n=0
    for length in range(1,7):
        for a in product(('000','100','101','110','111'),repeat=length):
            w=''.join(a).rstrip('0')
            if not w: continue
            x=rank(w)
            for gap in (0,1,2,3,7,18):
                v,h=wstep(w,len(w)+gap)
                assert rank(v)<x,(w,v,x,rank(v))
                n+=1
    print('Column comparisons',n)


L='100'
U=(((),),)  # The last two edges below one child of the root
def tree(k,stars):
    return (U,)*k + tuple(((),)*j for j in stars)


def code(k,a):
    if not k and not a:
        return 3*L+ROOT
    start=PAD+(PAD+ANCHOR)*k if k else ''
    return start+''.join(PAD*(i+(0 if k else 3))+L for i in a)+ROOT


def one(k,a,n):
    # n=t+1. Include an arbitrary preceding root ending with a delimiter.
    prev = BLOCK+ANCHOR+PAD+ROOT
    s=code(k,a)
    h=64*(n+1)*(len(prev+s)//3+1)
    if not a and not k:
        assert s==3*L+ROOT
        return 0
    if not a:
        inp=s[:-4]
        nx=[(k-1,(n,))]
        kind=3
    elif a[-1]:
        inp=s[:-6]
        nx=[(k,a[:-1]+(a[-1]-1,)*n)]
        kind=2
    elif k or len(a)>1:
        inp=code(k,a[:-1])[:-3]+'1'
        nx=[(k,a[:-1])]*n
        kind=1
    else:
        assert s==PAD*3+L+ROOT
        inp=3*L+'1'
        nx=[(0,())]*n
        kind=-1
    assert prune((tree(k,a),),n)==tuple(tree(*g) for g in nx)
    target=''.join(code(*g) for g in nx)
    assert len(target)<=n*len(s)
    if kind==-1:
        p,_=wstep(prev+PAD,h)
        assert p.startswith(prev+inp)
    else:
        assert s.startswith(inp)
    # No need to materialise the actual width.
    cap = len(prev)+len(target)*2+36
    assert cap<=h
    post,_=wstep(prev+inp,cap)
    if kind>=2:
        head=prev+target[:-(6 if kind==3 else 3)]
        assert post.startswith(head+'1')
        post,_=wstep(head+'1',cap)
        assert post.startswith(head+ROOT+PAD)
    elif kind==1:
        assert post.startswith(prev+target+PAD)
    else:
        assert post.startswith(prev+target+L*3)
    return kind


def extended():
    count=Counter()
    for k in range(6):
        for length in range(5):
            for a in product(range(4),repeat=length):
                for n in (4,9):
                    count[one(k,a,n)] += 1
    for n in (4,9,18):
        # An S produces a star with n leaf children and three spare L's.
        p,_=wstep(ROOT+PAD,12*n+100)
        assert p.startswith(ROOT+L*(n+3)+'1')
        p,_=wstep(ROOT+L*(n+3)+'1',12*n+100)
        assert p.startswith(ROOT+L*(n+3)+ROOT+L*3)
        assert prune((( ((),), ),),n)==(((),)*n,)
    print('Second-tree comparisons',sum(count.values()),dict(count))


def seed():
    a=set()
    assert sim(a,0,'D',5044)==(36,'J')
    w,h = '1011011101111101111111',35
    assert a==setbits(pairs(w,h),-13)
    assert groups(w)==[('01011011101111',1)]
    assert rank(w)==(((2,),()),)
    w,h,k=roundtrip(w,h)
    print('After first round',5044+k,h)
    assert 5044+k+32*(h+3)+100<10**6
    assert groups(w)==[('01011011101111',0),('0101101',0)]
    assert rank(w)==(((2,),),((1,0),))
    assert h==53
    w,h,k=roundtrip(w,h,27)
    assert 9260+k==30400 and h==134
    y=rank(w)
    assert y[:4]==(((2,),),((1,),)*4,((0,),),((0,),))
    assert [len(i) for i in y[4:]]==[7,2,2,1,1]
    for _ in range(4096-28): w,h=wstep(w,h)
    p=BLOCK+ANCHOR+LEAF+ANCHOR+2*LEAF
    r=BLOCK+(ANCHOR+PAD)*3+ANCHOR
    assert len(p)==21 and len(r)==27
    assert r+ROOT==code(4,())
    q=p+ROOT+r+ROOT+(PAD+ROOT)*2+(L*6+ROOT)*2
    assert h==4306 and w.startswith(q+L*3)
    assert len(q)==3*36
    j=(h-len(q))//9
    assert j==466 and 6*7**j>6**j*64*(10**26+2)*(38+1)
    print('Prefix after 4096 rounds',w[:117],h,j)


if __name__=='__main__':
    seed()
    check()
    extended()
