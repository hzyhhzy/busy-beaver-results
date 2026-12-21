"""Recheck the four-symbol program with 6,6,6,4 and a moving left edge."""
from itertools import product
from functools import lru_cache
from verify import run, read, HERE, tape
from bridge import raw

ROOT=(6,6,6,4)
A,B,C,D,E,F,G=range(1,8)

def ports(t,spec):
    assert (spec['states'],spec['symbols'],spec['implicit'])==(7,4,4)
    assert spec['roles']==dict(M=D,A=A,D=B,U=G,R=F,P=E,L=C)
    assert spec['inks']==dict(H=0,x=3,one=1,two=2)
    assert tuple(spec['root'])==ROOT
    seen=set()
    def step(s,c,w,d,q):
        assert t[s,c]==(w,d,q)
        seen.add((s,c))
    def window(s,h,word,dt,r,end,out):
        m=tape(list(map(int,word)))
        for i in range(dt):
            assert 0<=h<len(out)+1
            x=m.get(h,0)
            seen.add((s,x))
            w,d,s=t[s,x]
            if w:m[h]=w
            else:m.pop(h,None)
            h+=d
        assert (s,h,m)==(r,end,tape(list(map(int,out))))
    step(D,2,0,1,D)
    for s in (D,A):step(s,1,3,1,A)
    step(A,2,1,1,B)
    step(B,1,2,1,B)
    step(B,0,1,1,0)
    step(B,2,1,-1,G)
    for x,y in zip([1,2,3],[2,3,1]):step(G,x,y,-1,G)
    step(G,0,3,1,E)
    step(E,1,3,1,E)
    window(E,1,'32',2,F,1,'12')
    step(F,2,1,1,F)
    step(F,3,2,1,F)
    step(F,1,3,-1,G)
    step(F,0,0,-1,C)
    step(C,1,2,-1,C)
    step(C,2,1,-1,C)
    step(C,3,2,-1,A)
    step(A,3,1,-1,A)
    step(A,0,0,1,D)
    window(A,0,'',5,E,1,'332')
    step(E,3,3,-1,E)
    step(E,0,2,1,D)
    window(D,1,'23',2,G,-1,'10')
    window(D,3,'3322',20,A,-1,'222112')
    assert set(t)==seen

def one(t,w):
    W=4+w.count(1)
    items=[4+w[j:].count(1) for j,v in enumerate(w) if v==2]
    if not items:
        goal=raw(2*W,ROOT)
        dt,loc=2*W*W-W+17,1-W
    elif items[0]==W:
        goal=w[1:]
        dt,loc=1,1
    elif len(items)==1:
        i=w.index(2)
        goal=[3]*i+[1]+[2]*(len(w)-i-1)+[1]
        dt,loc=len(w)+1,0
    else:
        a,b,*tail=items
        goal=raw(W,[a+1]*b+tail)
        dt,loc=(2*W-1)*(b-1)+1+2*sum(u-3 for u in tail),2-b
    halt=len(items)==1 and items[0]!=W
    for j,s,p,m in run(t,D,w,dt):pass
    assert (j,s,p,m)==(dt,0 if halt else D,dt if halt else loc,tape(goal,loc)),(w,j,s,p,m)
    return dt,loc

def measured(W,root=ROOT):
    @lru_cache(None)
    def mul(a,b):
        if a==W:return b,0,1
        y,count,total=a+1,1,(2*W-1)*(b-1)+1
        for i in range(b-2,-1,-1):
            y,c,dt=mul(y,a+1)
            count+=c
            total+=dt+2*c*i*(a-2)
        return y,count,total
    y,total=root[0],0
    for i,b in enumerate(root[1:],1):
        y,c,dt=mul(y,b)
        total+=dt+2*c*sum(z-3 for z in root[i+1:])
    return y,total

def validate(f,direct=False):
    t,spec=read(f)
    if direct:
        print(f.name,(f/'machine.txt').read_text().strip(),D-1,3,
              *(''.join(map(str,raw(w,ROOT))) for w in [8,16,32]))
        return
    ports(t,spec)
    count=steps=0
    for n in range(4,13):
        for d in product((1,2),repeat=n):
            steps+=one(t,list(d))[0]
            count+=1
    for W in range(8,89):one(t,[1]*(W-4))
    trials=spec['blank_trials']
    assert [w for w,j,h in trials]==[8,16,32]
    for w,j,h in trials[:2]:
        for d,s,p,m in run(t,A,[],j):pass
        assert (d,s,p,m)==(j,D,h,tape(raw(w,ROOT),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        y,dt=measured(w)
        assert y==w
        extra,shift=one(t,[1]*(w-4))
        assert (j+dt+1+extra,h+len(ROOT)+shift)==(j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',trials)
    for w in (8,16,32,64,128):
        y,dt=measured(w)
        assert y==w
        print('width',w,'product steps',dt)

if __name__=='__main__':
    assert __debug__
    validate(HERE/'turn-7x4')
