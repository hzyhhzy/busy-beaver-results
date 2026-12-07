"""Check the stored search witnesses with Python 3.10+. No C++ compiler required.
To redo the entire search, see SEARCH.zh-CN.md. The default mode checks stored
positive witnesses and costs. --all-starts also replays negative startup tests.
"""
import sys
from pathlib import Path
from itertools import product
from collections import Counter

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
from verify_runtime import WIKI,NEW,parse,CASES

def code(q):
    return -1 if q=='Z' else 17 if q=='A' else 0 if q=='R' else ord(q)-65

def norm(raw):
    t=[None]*40
    for (q,b),(w,d,u) in parse(raw).items():
        t[code(q)*2+b]=(code(u)+1)*4+2*w+int(d==1)
    return tuple(t)
B=norm(NEW)
W=norm(WIKI)

def table(t):
    rows=[]
    for q,u in CASES:
        x=int(q not in 'NFRT')
        a=code(q)
        v=u
        mask=0
        for n in range(1,161):
            j=2*a+(v>>(1-x)&1)
            mask |= 1<<j
            e=t[j]
            assert 3<=e<=83
            v^=((e>>1&1)^(j&1))<<(1-x)
            a=e//4-1
            x+=2*(e&1)-1
            if a<0 or x not in (0,1):break
        else:raise AssertionError('pair did not stop or exit')
        rows.append((code(q),int(q not in 'NFRT'),u,a,x,v,n,mask))
    return rows

def read(path):
    for line in (HERE/path).read_text().splitlines():
        yield tuple(map(int,line.split()))

def compatible(t):
    out=table(t)
    for x,y in zip(ref,out,strict=True):
        if x[3]<0:assert y[3]<0
        else:assert x[:6]==y[:6]
    return tuple(y[6]-x[6] for x,y in zip(ref,out,strict=True))

def trial(t,k,limit):
    s=set()
    x=0
    q=k
    for i in range(limit+1):
        if q==12 and len(s)==10 and x+3 in s and x+5 in s and x-2 in s and x-3 in s:
            w=tuple(2*(j in s)+(j+1 in s) for j in range(x-13,x,2))
            if all(v in (1,2) for v in w[:5]+w[6:]):
                return i,x,int(''.join(map(str,w)))
        if q<0:return 'halt'
        e=t[2*q+(x in s)]
        if e&2:s.add(x)
        else:s.discard(x)
        q=e//4-1
        x+=2*(e&1)-1
    return None

ref=table(W)
def main():
    rows=list(read('timebase.in'))
    assert rows[0]==W and rows[1:]==ref
    assert next(read('lead1.in'))==B
    best=compatible(B)
    assert best==(0,2)+(0,)*25
    data=list(read('cores.dat'))
    assert len(data)==197
    full={}
    for row in data:
        r,h,*w=row
        delta=tuple(w[:27])
        core=w[27:]
        assert len(core)==40 and core.count(-1)==h and r<=6
        assert compatible(core)==delta
        holes=[i for i,x in enumerate(core) if x==-1]
        for parts in product(range(3,84),repeat=h):
            t=core.copy()
            for j,x in zip(holes,parts):t[j]=x
            if t.count(3)!=1 or sum(a!=b for a,b in zip(t,B))>6:continue
            assert compatible(t)==delta
            full[tuple(t)]=delta
    assert len(full)==1691
    joins={}
    for w in read('joins6.dat'):
        n,k,x,_,rep=w[:5]
        t=w[32:]
        assert len(t)==40 and full[t]==w[5:32]
        assert trial(t,k,n)==(n,x,rep)
        assert n<=232 and rep==1212232
        assert all(a<=b for a,b in zip(full[t],best))
        assert (t,k) not in joins
        joins[t,k]=(n,x,rep)
    assert len(joins)==93 and (B,17) in joins
    eq=sum(n==232 and full[t]==best for (t,k),(n,x,rep) in joins.items())
    assert eq==13
    print('Verified 197 records, 1691 tables, 93 joins, 13 identical time profiles.')
    witnesses=list(read('relaxed.dat'))
    assert len(witnesses)==3
    for j,u,k,v,q,cost,first,last in witnesses:
        t=list(B);t[j]=u;t[k]=v;t=tuple(t)
        assert compatible(t)==full[t]
        assert all(x<=y for x,y in zip(full[t],best))
        assert cost<=232 and first<=386 and last<=1810
        assert (t,q) in joins and joins[t,q][0]==cost
    print('None of the three relaxed survivors runs longer than the new machine.')
    if '--all-starts' in sys.argv:
        matches={}
        for t in full:
            for k in range(20):
                z=trial(t,k,16000)
                if isinstance(z,tuple):matches[t,k]=z
        assert matches==joins
        print('Checked all 33,820 starts through the finite cutoff.')
if __name__=='__main__':main()
