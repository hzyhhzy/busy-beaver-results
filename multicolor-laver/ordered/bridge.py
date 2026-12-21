"""Check four mixed-input programs. Independent of the search programs."""
from functools import lru_cache
from itertools import product
from verify import run, tape, read, HERE

def raw(w, items, implicit=4):
    out = []
    prev = w
    for a in items:
        assert max(3, implicit) <= a <= prev
        out.extend([1]*(prev-a)+[2])
        prev = a
    return out+[1]*(prev-implicit)

def ports(t, spec):
    if spec['implicit']==2:return two_ports(t,spec)
    seven = spec['symbols'] == 7
    assert (spec['states'],spec['symbols'],spec['implicit']) == ((4,7,4) if seven else (3,10,4))
    assert spec['root'] == [6]*(6 if seven else 2)+[5,4]
    assert spec['raw'] == ('24' if seven else '2413')
    q,v = spec['roles'],spec['inks']
    A,D,P,R = (q[k] for k in ('A','D','P','R'))
    assert (A,D,P,R) == ((1,2,3,4) if seven else (3,2,1,1))
    assert all(q[k]==A for k in ['U','ud'])
    assert all(q[k]==D for k in ['L','done','ret','pop'])
    assert all(q[k]==P for k in ['rd','check'])
    assert all(q[k]==R for k in ['entry','fix'])
    Y,x,e,f,d,s,c = (4,6,5,5,5,2,1) if seven else (6,8,9,7,7,4,9)
    assert [v[k] for k in ['Y','x','e1','d','gx','d1','H','c3','B','Z0','Z1']]==[Y,x,e,d,d,x,3,c,1,d,x]
    assert v.get('first',e)==f and v.get('S',2)==s
    used=set()
    def step(r,a,b,delta,j):
        assert t[r,a] == (b,delta,j), (r,a)
        used.add((r,a))
    def window(r,h,seq,count,exit_state,direction,result):
        length=max(len(seq),len(result))+4
        a=list(map(int,seq.ljust(length,'0')))
        # At a right exit no unused cells may be touched.
        if direction==1:
            length=max(len(seq),len(result))
            a=a[:length]
        for _ in range(count):
            assert 0<=h<length
            used.add((r,a[h]))
            a[h],mov,r=t[r,a[h]]
            h+=mov
        assert (h,r)==((-1 if direction<0 else length),exit_state)
        assert a==list(map(int,result.ljust(length,'0'))), (seq,a,result)
    step(A,1,x,1,A)
    window(A,1,f'{Y}2',3,A,1,f'0{Y}')
    window(A,1,f'{x}2',3,D,1,f'{f}{e}')
    step(D,1,x,1,D)
    step(D,3,1,1,0)
    step(D,2,c,-1,A)
    step(A,x,d,-1,A)
    step(A,e,2,-1,A)
    step(A,f,s,-1,A)
    step(A,0,x,1,P)
    step(A,Y,x,1,P)
    step(P,d,x,1,P)
    window(P,1,f'{x}{s}',3,R,1,f'{f}{e}')
    step(R,2,e,1,R)
    step(R,d,x,1,R)
    step(R,c,d,-1,A)
    step(R,1,d,-1,A)
    step(R,3,3,-1,D)
    step(D,f,2,-1,D)
    step(D,e,2,-1,D)
    step(D,x,1,-1,D)
    step(D,0,Y,1,A)
    step(P,1,d,-1,A)
    if seven:
        window(A,0,'3',3,D,-1,'34')
        window(D,3,'0004',7,P,1,'0666')
        window(P,0,'34',1,D,-1,'24')
        path=[(7,'5221'),(10,'52225'),(22,'5222252123'),(18,'52222252523'),(24,'122222212123')]
    else:
        window(A,0,'3',1,D,-1,'5')
        window(D,3,'0006',11,P,1,'0888')
        window(P,0,'5',7,D,-1,'2413')
        path=[(15,'747272'),(16,'12212123')]
    seq=str(x)*2+spec['raw']
    for j,(dt,suffix) in enumerate(path):
        window(A if not j else P,2 if not j else 1,seq,dt,D if j+1==len(path) else A,-1,suffix)
        seq=str(x)+suffix
    assert list(map(int,suffix))==raw(7,spec['root'])+[3]
    assert used==set(t), set(t)-used

def two_ports(t,spec):
    ten=spec['symbols']==10
    assert (spec['states'],spec['symbols'])==((3,10) if ten else (5,6))
    low=spec['root']==[6]*6+[5,3,3,3]
    assert spec['root']==[6]*6+[5,4] or (ten and low)
    assert low or spec['raw']==('21127' if ten else '2151')
    q,v=spec['roles'],spec['inks']
    A,D,L,P,U=(1,2,2,3,1) if ten else (1,2,3,4,5)
    assert [q[k] for k in ['A','D','L','P','U','R','rd','ret','ud','done']]==[A,D,L,P,U,P,P,L,U,L]
    Y,x,d,f,e,H,s=(6,8,7,4,9,3,4) if ten else (5,3,4,1,2,0,3)
    if low:f=7
    assert [v[k] for k in ['Y','x','d','first','e1','H','S','Z1','gx','Z0','B','d1']]==[Y,x,d,f,e,H,s,x,d,d,1,x]
    used=set()
    def check(r,a,b,delta,j):
        assert t[r,a]==(b,delta,j),(r,a)
        used.add((r,a))
    def window(r,h,seq,dt,end,dir,result):
        n=max(len(seq),len(result))+(5 if dir<0 else 0)
        w=list(map(int,seq.ljust(n,'0')))
        for _ in range(dt):
            assert 0<=h<n
            used.add((r,w[h]))
            w[h],delta,r=t[r,w[h]]
            h+=delta
        assert (r,h,w)==(end,-1 if dir<0 else n,list(map(int,result.ljust(n,'0'))))
    check(A,1,x,1,A)
    window(A,1,f'{Y}2',3,A,1,f'0{Y}')
    window(A,1,f'{x}2',3,D,1,f'{f}{e}')
    check(D,1,x,1,D)
    check(D,2,x,1,P)
    check(D,H,1,1,0)
    check(U,x,d,-1,U)
    check(U,e,2,-1,U)
    check(U,f,s,-1,U)
    check(U,0,x,1,P)
    check(U,Y,x,1,P)
    check(P,d,x,1,P)
    window(P,1,f'{x}{s}',3,P,1,f'{f}{e}')
    check(P,1,d,-1,U)
    check(P,2,e,1,P)
    check(P,H,H,-1,L)
    check(L,x,1,-1,L)
    check(L,f,2,-1,L)
    check(L,e,2,-1,L)
    check(L,0,Y,1,A)
    check(L,Y,0,1,P)
    if low:
        assert spec['raw']=='2221224252'
        window(A,3,'8883',44,L,-1,'111455552')
        window(P,4,'8888455552',61,L,-1,'1112221224252')
        path=[(11,'742727224252'),(92,'742272427722273'),(36,'1222222121122213')]
    elif ten:
        window(A,0,'3',1,L,-1,'4')
        window(P,1,'84',18,L,-1,'21127')
        path=[(17,'74277747'),(24,'7422774247'),(24,'74222742757'),
              (28,'742222422773'),(18,'7422227522773'),(28,'12222221212113')]
    else:
        window(A,0,'0',5,L,-1,'51')
        window(P,0,'51',9,L,-1,'2151')
        path=[(27,'32421211'),(12,'322424211'),(18,'3222424241'),
              (22,'32222424244'),(26,'222222121211')]
    seq=str(x)*2+spec['raw']
    for j,(dt,suffix) in enumerate(path):
        window(A if not j else P,2 if not j else 1,seq,dt,L if j+1==len(path) else U,-1,suffix)
        seq=str(x)+suffix
    assert list(map(int,suffix))==raw(7 if ten else 6,spec['root'],2)+([H] if H else [])
    assert used==set(t),set(t)-used

def one(t,spec,w):
    k=spec['implicit']
    W=w.count(1)+k
    H=spec['inks']['H']
    n=spec['symbols']==7
    a=spec['roles']['A']
    Y=spec['inks']['Y']
    x=spec['inks']['x']
    e=spec['inks']['e1']
    f=spec['inks'].get('first',e)
    src=[Y]+w+[H]
    items=[k+w[i:].count(1) for i,c in enumerate(w) if c==2]
    if not items:
        out=spec['root']
        dt=2*W*W+(15*W+21 if n else 3*W+18)
        shift=-W-3 if n else -W
        if k==2:
            large=spec['symbols']==10
            dt=2*W*W+(21*W+81 if large else 17*W+66)
            shift=-W-(3 if large else 2)
            if out[-1]==3:dt,shift=2*W*W+9*W+200,-W
    elif items[0]==W:
        out,dt,shift=items[1:],3,1
    elif len(items)==1:
        out=None
    else:
        p,b,*z=items
        out=[p+1]*b+z
        dt=2*W+2+(b-2)*(2*W-1)+2*sum(j-3 for j in z)
        if k==2:dt=2*W+4+(b-2)*(2*W+3)+2*sum(j-1 for j in z)
        shift=2-b
    if out is not None:
        expected=tape([Y]+raw(W if items else 2*W,out,k)+[H],shift)
    for j,s,h,m in run(t,a,src,24*(len(w)+8)**2,start=1):
        if not s:
            assert out is None and j==len(w)+3 and h==len(w)+2
            i=w.index(2)
            assert m==tape([Y]+[x]*(i-1)+[f,e]+[x]*(len(w)-i-1)+[1])
            return j,h
        if out is not None and j==dt:
            assert s==a and h==shift+1 and m==expected, (w,j,s,h,shift,expected,m)
            return j,shift
    raise AssertionError(w)

@lru_cache(None)
def measured(W,root,k=4):
    @lru_cache(None)
    def mul(a,b):
        if a == W:return b,0,3
        y,count,total=a+1,1,2*W+2+(b-2)*(2*W-1)
        if k==2:total=2*W+4+(b-2)*(2*W+3)
        for i in range(b-2,-1,-1):
            y,c,dt=mul(y,a+1)
            count+=c
            total+=dt+2*c*i*(a+2-k)
        return y,count,total
    y,total=root[0],0
    for i,b in enumerate(root[1:],1):
        y,c,dt=mul(y,b)
        total+=dt+2*c*sum(u+1-k for u in root[i+1:])
    return y,total

def validate(f,direct=False):
    t,spec=read(f)
    a,Y,root=spec['roles']['A'],spec['inks']['Y'],tuple(spec['root'])
    k0=spec['implicit']
    def goal(w):return [Y]+raw(w,root,k0)+[spec['inks']['H']]
    if direct:
        print(f.name,(f/'machine.txt').read_text().strip(),-a,3,*(''.join(map(str,goal(w))) for w in (8,16,32)))
        return
    ports(t,spec)
    count=steps=0
    for n in range(4,13):
        for d in product((1,2),repeat=n):
            steps+=one(t,spec,list(d)+[1]*(root[-1]-k0))[0]
            count+=1
    for w in range(8,89):one(t,spec,[1]*(w-k0))
    trials=spec['blank_trials']
    assert [w for w,j,h in trials]==[8,16,32]
    for w,j,h in trials[:2]:
        for i,s,k,m in run(t,1,[],j):pass
        assert (i,s,k,m)==(j,a,h+1,tape(goal(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        result,dt=measured(w,root,k0)
        assert result==w
        retry,offset=one(t,spec,[1]*(w-k0))
        assert (j+dt+3+retry,h+len(root)+offset)==(j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',trials)
    for w in [8,16,32,64,128]:
        y,dt=measured(w,root,k0)
        assert y==w
        print('width',w,'product steps',dt)

if __name__=='__main__':
    assert __debug__
    for f in sorted(HERE.glob('bridge-*/'))+sorted(HERE.glob('sixfold-*/'))+sorted(HERE.glob('lower-*/')):validate(f)
