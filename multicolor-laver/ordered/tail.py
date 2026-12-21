"""Three states, nine symbols. Read and replay the actual transition table."""
from itertools import product
from verify import HERE, read, run, tape
from bridge import raw, measured

ROOT=(6,6,6,4)

def goal(W):
    return [5]+raw(W,ROOT)+[3,2]

def ports(t,spec):
    assert (spec['states'],spec['symbols'],spec['implicit'])==(3,9,4)
    assert spec['guard']==2 and tuple(spec['root'])==ROOT and spec['raw']=='31'
    assert [spec['inks'][a] for a in ('x','d','first','e1','H','Y','S')]==[7,6,6,8,3,5,0]
    assert [spec['roles'][a] for a in ('A','D','L','R','U','P')]==[1,2,2,3,1,3]
    seen=set()
    def step(s,c,w,d,q):
        assert t[s,c]==(w,d,q),(s,c)
        seen.add((s,c))
    def window(s,h,word,dt,r,end,out):
        k=max(len(word),len(out))+(0 if end>=0 else 8)
        a=list(map(int,word.ljust(k,'0')))
        for j in range(dt):
            assert 0<=h<k
            seen.add((s,a[h]))
            a[h],delta,s=t[s,a[h]]
            h+=delta
        assert (s,h,a)==(r,end,list(map(int,out.ljust(k,'0')))), (word,a,h,s)
    A,B,C=1,2,3
    step(A,1,7,1,A)
    window(A,1,'52',3,A,2,'05')
    window(A,1,'72',3,B,2,'68')
    step(B,1,7,1,B)
    step(B,3,1,1,0)
    step(B,2,1,-1,A)
    step(A,7,6,-1,A)
    step(A,6,0,-1,A)
    step(A,8,2,-1,A)
    step(A,0,7,1,C)
    step(A,5,7,1,C)
    step(C,6,7,1,C)
    window(C,1,'70',3,C,2,'68')
    step(C,2,8,1,C)
    step(C,1,6,-1,A)
    step(C,3,3,-1,B)
    step(B,7,1,-1,B)
    step(B,6,2,-1,B)
    step(B,8,2,-1,B)
    step(B,0,5,1,A)
    window(A,0,'32',5,B,-1,'31')
    step(B,5,1,-1,A)
    window(A,2,'7731',15,A,-1,'6061232')
    window(C,1,'76061232',10,A,-1,'60266232')
    window(C,1,'760266232',16,B,-1,'122211232')
    assert set(t)==seen,set(t)-seen

def one(t,w):
    W=4+w.count(1)
    items=[4+w[j:].count(1) for j,v in enumerate(w) if v==2]
    if not items:
        result=goal(2*W)
        dt,shift=2*W*W+7*W+9,-W-1
    elif items[0]==W:
        result=[5]+w[1:]+[3,2]
        dt,shift=3,1
    elif len(items)==1:
        i=w.index(2)
        result=[5]+[7]*(i-1)+[6,8]+[7]*(len(w)-i-1)+[1,2]
        dt,shift=len(w)+3,0
    else:
        a,b,*tail=items
        result=[5]+raw(W,[a+1]*b+tail)+[3,2]
        dt=2*W+2+(b-2)*(2*W-1)+2*sum(u-3 for u in tail)
        shift=2-b
    halt=len(items)==1 and items[0]<W
    for j,s,h,m in run(t,1,[5]+w+[3,2],dt,1):pass
    assert (j,s,h,m)==(dt,0 if halt else 1,len(w)+2 if halt else shift+1,tape(result,shift)),(w,j,s,h,m)
    return dt,shift

def validate(path,direct=False):
    t,spec=read(path)
    if direct:
        print(path.name,(path/'machine.txt').read_text().strip(),-1,3,*(''.join(map(str,goal(w))) for w in [8,16,32]))
        return
    ports(t,spec)
    count=steps=0
    for n in range(4,13):
        for w in product([1,2],repeat=n):
            steps+=one(t,list(w))[0]
            count+=1
    for w in range(8,89):one(t,[1]*(w-4))
    trials=spec['blank_trials']
    assert [w for w,j,h in trials]==[8,16,32]
    for w,j,h in trials[:2]:
        for d,s,p,m in run(t,1,[],j):pass
        assert (d,s,p,m)==(j,1,h+1,tape(goal(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        y,cost=measured(w,ROOT)
        dt,shift=one(t,[1]*(w-4))
        assert y==w and (j+cost+3+dt,h+len(ROOT)+shift)==(j2,h2)
    print(path.name,'rules',len(t),'short words / steps',count,steps,'blank',trials)
    for w in (8,16,32,64,128):
        y,dt=measured(w,ROOT)
        assert y==w
        print('width',w,'product steps',dt)

if __name__=='__main__':
    assert __debug__
    validate(HERE/'tail-3x9')
