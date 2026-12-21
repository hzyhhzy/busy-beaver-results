"""Independent checks for the three four-state programs with repeated self-application."""
from itertools import product
from functools import lru_cache
from verify import HERE, read, run, tape
from bridge import raw

FLAGS = {
    8: (['4','44'],[3,2],[26,16]),
    9: (['4','44','484','4884'],[3,5,9,6],[26,16,18,20]),
    10: (['4','44','48','494','484','498','488','4994','4894'],
         [3,3,5,5,5,5,7,5,4],[26,16,24,18,32,26,28,20,42]),
}
ROOT = (6,6,6,6,6,6,5,4)

def ports(t,spec):
    n=spec['symbols']
    flags,advance,reset=FLAGS[n]
    assert (spec['states'],spec['implicit'],spec['squares']) == (4,3,len(flags)-1)
    assert spec['flags']==flags and spec['raw']=='2424' and tuple(spec['root'])==ROOT
    q=spec['roles']
    assert [q[x] for x in ('A','D','check','entry','fix','P','U','R','L','rd','ret','done','pop')]==[4,2,1,1,1,3,4,1,2,3,2,2,2]
    assert [spec['inks'][x] for x in ('x','Y','H','e1','FRESH','S','d','T')]==[7,5,4,6,3,3,6,0]
    used=set()
    def step(st,a,b,d,end):
        assert t[st,a]==(b,d,end)
        used.add((st,a))
    def window(s,h,input_word,dt,out,stop,pos):
        m=max(len(input_word),len(out))
        if pos!=m or not stop:m+=10
        w=list(map(int,input_word.ljust(m,'0')))
        for _ in range(dt):
            assert s and 0<=h<m
            used.add((s,w[h]))
            w[h],d,s=t[s,w[h]]
            h+=d
        assert (s,h)==(stop,pos),(input_word,dt,s,h,pos)
        if stop:assert w==list(map(int,out.ljust(m,'0'))),(input_word,out,w)
    A,B,C,D=1,2,3,4
    step(D,1,7,1,D)
    window(D,1,'52',3,'05',D,2)
    window(D,1,'72',3,'63',B,2)
    step(B,1,7,1,B)
    step(B,2,6,-1,D)
    step(B,3,1,-1,D)
    for a in (0,5): step(D,a,7,1,C)
    step(D,7,6,-1,D)
    for a in (6,3): step(D,a,3,-1,D)
    step(C,6,7,1,C)
    window(C,1,'73',3,'66',A,2)
    for a in (2,3): step(A,a,6,1,A)
    step(A,6,7,1,A)
    step(A,1,6,-1,D)
    step(A,4,4,-1,B)
    step(B,6,2,-1,B)
    step(B,7,1,-1,B)
    step(B,0,5,1,D)
    step(C,1,6,-1,D)
    for i,f in enumerate(flags):
        window(D,3,'777'+f,reset[i],'111024',B,-1)
        if i+1==len(flags):window(B,0,f,advance[i],'',0,2)
        else:window(B,0,f,advance[i],flags[i+1],B,-1)
    window(B,3,'00051',8,'00777',C,5)
    window(C,1,'7024',4,'2424',B,-1)
    seq='772424'
    path=[(17,'66312'),(10,'663362'),(24,'66333631024'),(18,'663333636024'),
          (24,'6633333636364'),(28,'11222222121214')]
    for i,(dt,v) in enumerate(path):
        window(D if not i else C,2 if not i else 1,seq,dt,v,D if i<5 else B,-1)
        seq='7'+v
    assert list(map(int,v))==raw(8,ROOT,3)+[4]
    assert set(t)==used,set(t)-used

def goal(w):
    return [5]+raw(w,ROOT,3)+[4]

def one(t,n,w,i):
    W=w.count(1)+3
    items=[3+w[j:].count(1) for j,c in enumerate(w) if c==2]
    flags,advance,reset=FLAGS[n]
    def tail(idx):return list(map(int,flags[idx]))
    src=[5]+w+tail(i)
    if not items:
        dt,shift=2*W*W+19*W+61+reset[i]-26,-W-3
        out=goal(2*W)
    elif items[0]==W:
        dt,shift,out=3,1,[5]+w[1:]+tail(i)
    elif len(items)>1:
        a,b,*rest=items
        dt=(b-1)*(2*W+1)+1+2*sum(x-2 for x in rest)
        shift=2-b
        out=[5]+raw(W,[a+1]*b+rest,3)+tail(i)
    elif i+1<len(flags):
        a=items[0]
        dt=a*(2*W+1)+1+advance[i]-3
        shift=1-a
        out=[5]+raw(W,[a+1]*a,3)+tail(i+1)
    else:
        dt=W+advance[i]
        out=None
    for j,s,h,m in run(t,4,src,dt,1):pass
    assert j==dt,(W,items,i,j,dt)
    if out is None:
        assert s==0 and h==W+1
        return dt,0
    assert (s,h,m)==(4,shift+1,tape(out,shift)),(W,items,i,j,dt,h,shift,m,out)
    return dt,shift

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a==W:return b,0,3
        y,count,cost=a+1,1,(b-1)*(2*W+1)+1
        for i in range(b-2,-1,-1):
            y,m,dt=mul(y,a+1)
            cost+=dt+2*m*i*(a-1)
            count+=m
        return y,count,cost
    y,total=ROOT[0],0
    for j,b in enumerate(ROOT[1:],1):
        y,m,dt=mul(y,b)
        total+=dt+2*m*sum(x-2 for x in ROOT[j+1:])
    return y,total

def validate(path,direct=False):
    t,spec=read(path)
    if direct:
        print(path.name,(path/'machine.txt').read_text().strip(),-4,3,*(''.join(map(str,goal(w))) for w in (8,16,32)))
        return
    n=spec['symbols']
    ports(t,spec)
    flags=FLAGS[n][0]
    count=steps=0
    for k in range(4,13):
        for d in product([1,2],repeat=k):
            for i in sorted({0,len(flags)-1}):
                steps+=one(t,n,list(d)+[1],i)[0]
                count+=1
    for i in range(len(flags)):
        for w in range(8,89):
            one(t,n,[1]*(w-3),i)
        for w in range(8,30):
            for a in range(4,w):
                one(t,n,raw(w,[a],3),i)
                one(t,n,raw(w,[a,4],3),i)
    trials=spec['blank_trials']
    assert [w for w,j,h in trials]==[8,16,32]
    for w,j,h in trials[:2]:
        for b,s,p,m in run(t,1,[],j):pass
        assert (b,s,p,m)==(j,4,h+1,tape(goal(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        y,cost=measured(w)
        dt,shift=one(t,n,[1]*(w-3),0)
        assert y==w and (j+cost+3+dt,h+len(ROOT)+shift)==(j2,h2)
    print(path.name,'flags',len(flags),'rules',len(t),'short words / steps',count,steps,'blank',trials)
    for w in (8,16,32,64,128):
        y,dt=measured(w)
        assert y==w
        print('width',w,'product steps',dt)

if __name__=='__main__':
    assert __debug__
    for path in sorted(HERE.glob('cascade-*/')):validate(path)
