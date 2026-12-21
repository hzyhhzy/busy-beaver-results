"""Stack expansion retaining 3's when removing leading zero elements."""
from functools import lru_cache
from itertools import product
from verify import run, tape, read, HERE

def root(W):
    return [1]*(W-5)+[2,1,2,1]

def checks(t,spec):
    A,B,C,D,E,F,G = range(1,8)
    assert (spec['states'],spec['symbols'],spec['implicit']) == (7,4,3)
    assert spec['roles'] == dict(A=G,next=G,D=B,fix=B,L=C,M=D,add=D,P=E,R=F,U=A)
    assert spec['inks'] == {a:i for i,r in enumerate(['0 Y H','1 c2 e1','2 S','G bar d d1 gx x']) for a in r.split()}
    assert spec['ports'] == dict(window=12)
    seen=set()
    def ck(s,i,v,d,u):
        assert t[s,i] == (v,d,u)
        seen.add((s,i))
    ck(D,2,3,1,D)
    ck(D,1,0,1,G)
    ck(G,1,3,1,G)
    ck(G,2,1,1,B)
    ck(B,1,3,1,B)
    ck(B,0,1,1,0)
    ck(B,2,1,-1,A)
    ck(A,1,2,-1,A)
    ck(A,3,3,-1,A)
    ck(A,0,3,-1,D)
    ck(D,0,0,1,E)
    ck(D,3,0,1,E)
    ck(E,3,3,1,E)
    ck(E,2,3,-1,B)
    ck(B,3,1,1,G)
    ck(G,3,1,1,F)
    ck(F,1,3,-1,A)
    ck(F,3,3,1,F)
    ck(F,2,1,1,F)
    ck(F,0,0,-1,C)
    ck(C,1,2,-1,C)
    ck(C,3,1,-1,C)
    ck(C,0,0,1,D)
    ck(G,0,0,-1,C)
    ck(E,0,1,-1,E)
    ck(E,1,2,1,E)
    ck(C,2,1,-1,C)
    s,h,w=E,3,[2,2,2]+[0]*6
    for _ in range(spec['ports']['window']):
        assert 0<=h<len(w)
        seen.add((s,w[h]))
        w[h],d,s=t[s,w[h]]
        h+=d
    assert (s,h,w)==(C,-1,[2,1,2,1]+[0]*5)
    assert seen==set(t)

def step(t,w,past):
    W=w.count(1)+3
    a=[3+w[i:].count(1) for i,c in enumerate(w) if c==2]
    old=-len(past)
    if not a:
        assert past[-W:]==[0]+[3]*(W-1)
        off=1-W
        target=tape(past[:-W+1]+root(2*W),old)
        cost=W*W+11
    elif w[0]==2:
        off=1
        target=tape(past+[3]+w[1:],old)
        cost=1
    elif len(a)==1:
        target=None
    else:
        i,b,*tail=a
        off=2-b
        n=[1]*(W-i-1)+[2]*b+[1]*(i-b+1)+w[W-b+2:]
        target=tape(past[:1-b]+[0]+n,old)
        cost=b*(2*W+1)+2*sum(z-2 for z in tail)
    for j,s,h,m in run(t,4,past+w,30*(len(w)+6)**2,start=len(past)):
        h+=old
        if not s:
            assert target is None and j==len(w)+1 and h==len(w)+1
            assert m==tape(past+[0]+[3 if v==1 else 1 for v in w[1:]]+[1])
            return j
        if j and s==4 and target is not None and h==off:
            if m=={i-old:v for i,v in target.items()}:
                assert j==cost,(w,cost,j)
                return j
    raise AssertionError(('step',w,past,cost))

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a==W:return b,0,1
        y,c,dt=a+1,1,b*(2*W+1)
        for i in range(b-2,-1,-1):
            y,k,d=mul(y,a+1)
            c+=k
            dt+=d+2*k*i*(a-1)
        return y,c,dt
    return mul(5,4)

def history(W,old):
    # A subproduct moves the start of the active stack right by one.
    # Its writes to the left of the new start form a contiguous suffix.
    def update(s,u):
        return (s[:1-len(u)] if len(u)>1 else s)+u
    @lru_cache(None)
    def mul(a,b):
        if a==W:return b,'3'
        y,s=a+1,'0'
        for _ in range(b-1):
            y,c=mul(y,a+1)
            s=update(s,c)
        return y,s
    y,u=mul(5,4)
    assert y==W
    h=update(old,u)+'3'
    assert h.endswith('03'*2+'0'+'3'*(W-1))
    return h[:1-W].lstrip('0')

def trials():
    j,h,past=57,-1,''
    for W in (8,16,32):
        yield W,j,h,past
        if W<32:
            past=history(W,past)
            y,_,dt=measured(W)
            assert y==W
            j+=dt+1+W*W+11
            h+=3-W

def validate(f,direct=False):
    t,spec=read(f)
    if direct:
        print(f.name,(f/'machine.txt').read_text().strip(),3,3,
              *(p+'@'+''.join(map(str,root(w))) for w,j,h,p in trials()))
        return
    checks(t,spec)
    count=steps=0
    for n in range(4,13):
        for word in product((1,2),repeat=n-1):
            if 2 not in word:continue
            for pat in ([0,3],[3,3],[0,0]):
                steps+=step(t,list(word)+[1],pat*10)
                count+=1
    for w in range(8,64):
        step(t,[1]*(w-3),[3,0]*4+[0]+[3]*(w-1))
    ts=list(trials())
    for w,j,h,p in ts[:2]:
        for i,s,k,m in run(t,1,[],j):pass
        assert (i,s,k,m)==(j,4,h,tape(list(map(int,p))+root(w),h-len(p)))
    assert spec['blank_trials']==[list(r) for r in ts]
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h,p in ts])
    for w in (8,16,32,64,128,256):
        y,c,dt=measured(w)
        assert y==w
        print('width',w,'product steps',dt)
if __name__=='__main__':
    assert __debug__
    validate(HERE/'history-7x4')
