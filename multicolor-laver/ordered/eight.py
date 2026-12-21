"""Check a direct expansion of 5*8 into eight copies of 6, without using the synthesis code."""
from functools import lru_cache
from itertools import product
from verify import read,run,tape,HERE

def root(W,t,k=8):
    assert k in (2,4,6,8)
    return [1]*(W-6)+[2]*k+([1,2,1,2] if k!=8 else [1,1])+[1]*(4-t)

def rules(table,spec):
    v,q = spec['inks'],spec['roles']
    t = spec['implicit']
    assert t in (2,3,4)
    start='A' if t==4 else 'M'
    H,x,d,e,y,g = (v[k] for k in 'H x d e1 d1 gx'.split())
    assert x and e and y and e != y and d not in (1,2) and H not in (1,2)
    used = set()
    def step(state,c,w,dir,dest):
        key = q[state],c
        assert table[key] == (w,dir,q[dest] if dest else 0), (key,table[key])
        used.add(key)
    def L(s,c,w,k): step(s,c,w,-1,k)
    def R(s,c,w,k): step(s,c,w,1,k)
    if t==4:
        T=v['T']
        L('A',2,T,'check')
        R('check',0,0,'pop')
        R('pop',T,0,'A')
        R('check',x,e,'entry')
        R('entry',T,e,'D')
    else:
        R('M',2,0,'M')
        R('M',1,x,'A')
        R('A',2,e,'D')
    R('A',1,x,'A')
    R('D',1,y,'D')
    R('D',H,1,None)
    R('R',2,e,'R')
    R('R',d,y,'R')
    L('U',e,2,'U')
    L('U',y,d,'U')
    L('L',e,2,'L')
    L('L',y,1,'L')
    R('P',g,x,'P')
    if t==2:
        assert g != 2
        L('D',2,1,'U')
        R('R',1,y,'F')
        R('F',2,e,'F')
        L('F',1,1,'U')
        L('F',H,H,'L')
        L('U',x,g,'U')
        R('U',0,x,'P')
        L('P',2,2,'fix')
        R('fix',x,e,'R')
        L('L',x,1,'L')
        R('L',0,0,'skip')
        R('skip',1,0,'M')
    elif t==4:
        assert H!=d and g!=2
        L('D',2,1,'U')
        L('R',1,d,'U')
        L('R',H,H,'L')
        L('U',x,g,'U')
        R('U',0,x,'P')
        L('P',2,2,'fix')
        R('fix',x,e,'R')
        L('L',x,1,'L')
        R('L',0,0,'A')
    else:
        T = v['T']
        assert H!=d and g!=T and x not in (e,y)
        L('D',2,d,'U')
        L('R',1,d,'U')
        L('R',H,H,'L')
        L('U',x,T,'grow')
        L('grow',x,g,'grow')
        R('grow',0,x,'P')
        R('P',T,e,'R')
        L('L',x,2,'W')
        L('W',x,1,'W')
        R('W',0,0,'M')
    # Retire one input cell per cycle. The old right block is converted back to 1s.
    z,l = v['z'],v['l']
    assert q['rev']==q[start] and v['Z']==x and z!=l
    L('A',H,H,'ret')
    L('ret',x,1,'ret')
    R('ret',0,x,'delta')
    L('delta',1,l,'ud')
    L('ud',x,z,'ud')
    R('ud',0,x,'p')
    R('p',z,x,'p')
    R('p',l,0,start)
    L('done',x,1,'done')
    if t==2:
        R('done',0,0,'ds')
        R('ds',1,0,'M')
    else:
        R('done',0,0,start)
    # The fixed right window. Each left exit in ud adds one cell to the exterior.
    ports=spec['ports']
    u,rows=ports['left'],ports['stages']
    assert 0<u<2*(8-t)
    w=[x]*u+[0,H]+[0]*28
    h,s=u+1,q[start]
    for i,(dt,target) in enumerate(rows):
        for _ in range(dt):
            assert 0<=h<len(w)
            used.add((s,w[h]))
            w[h],dr,s=table[s,w[h]]
            h+=dr
        assert h==-1 and s==q['done' if i+1==len(rows) else 'ud']
        assert w==list(map(int,target.ljust(len(w),'0')))
        h,s=0,q['p']
    width=u+2*t-(len(rows)-1)+(t==2)
    assert width>=6
    final=root(width,t,spec.get('sixes',8))+[H]
    assert len(final)<=len(w) and w==final+[0]*(len(w)-len(final))
    assert used==set(table), sorted(set(table)-used)

def expansion(W,b,t):
    return (2*W+3)*b if t==2 else 2*W+2*(t==4)+(b-2)*(2*W-1)

def one(table,spec,w):
    v,q,t=spec['inks'],spec['roles'],spec['implicit']
    start=q['A' if t==4 else 'M']
    m=w.count(1)
    W=m+t
    vals=[t+w[i:].count(1) for i,c in enumerate(w) if c==2]
    if not vals:
        assert W>=8
        target=root(2*W,t,spec.get("sixes",8))
        rows=spec['ports']['stages']
        l=2*m-spec['ports']['left']
        e=len(rows)-1
        elapsed=3*m*m+6*m+sum(row[0] for row in rows)+e*(2*l+e)+l+e+1+(t==2)
        offset=-m-1-e+(t==2)
    elif w[0]==2:
        target,elapsed,offset=w[1:],3 if t==4 else 1,1
    elif len(vals)==1:
        target=None
    else:
        a,b,*tail=vals
        target=[1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        elapsed=expansion(W,b,t)+2*sum(z+1-t for z in tail)
        offset=2-b
    for j,s,h,mem in run(table,start,w+[v['H']],20*(len(w)+6)**2):
        if not s:
            assert target is None and j==len(w)+1+2*(t==4) and h==len(w)+1
            assert mem==tape([v['x']]*(W-vals[0]-(t==4))+[v['e1']]*(1+(t==4))+[v['d1']]*(vals[0]-t)+[1])
            return j,h
        if j and target is not None and s==start and mem==tape(target+[v['H']],h):
            assert (j,h)==(elapsed,offset),(w,j,h,elapsed,offset)
            return j,h
    raise AssertionError(w)

@lru_cache(None)
def measured(W,t,k=8):
    @lru_cache(None)
    def mul(a,b):
        if a==W: return b,0,3 if t==4 else 1
        y,n,c=a+1,1,expansion(W,b,t)
        for i in range(b-2,-1,-1):
            y,k,j=mul(y,a+1)
            n+=k
            c+=j+2*k*i*(a+2-t)
        return y,n,c
    seq=[6]*k+([5,4] if k!=8 else [])
    y,dt=6,0
    for i in range(1,len(seq)):
        y,n,j=mul(y,seq[i])
        dt+=j+2*n*sum(x+1-t for x in seq[i+1:])
    return y,dt

def validate(f,direct=False):
    table,spec=read(f)
    t,H,M=spec['implicit'],spec['inks']['H'],spec['roles']['A' if spec['implicit']==4 else 'M']
    count6=spec.get('sixes',8)
    if direct:
        print(f.name,(f/'machine.txt').read_text().strip(),M-1,3,
              *(''.join(map(str,root(W,t,count6)+[H])) for W in (8,16,32)))
        return
    rules(table,spec)
    count=steps=0
    for i in range(2,12):
        for seq in product((1,2),repeat=i):
            w=list(seq)+[1]*(4-t)
            if 2 not in w and w.count(1)+t<8:continue
            steps+=one(table,spec,w)[0]
            count+=1
    trials=spec['blank_trials']
    assert [w for w,j,h in trials]==[8,16,32]
    for w,j,h in trials[:2]:
        for i,s,k,m in run(table,1,[],j):pass
        assert (i,s,k,m)==(j,M,h,tape(root(w,t,count6)+[H],h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        y,dt=measured(w,t,count6)
        assert y==w
        duration,dh=one(table,spec,[1]*(w-t))
        assert (j+dt+1+2*(t==4)+duration,h+count6+2*(count6!=8)+dh)==(j2,h2)
    print(f.name,'rules',len(table),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in (8,16,32,64,128,256):
        x,dt=measured(w,t,count6)
        assert x==w
        print('width',w,'product steps',dt)
if __name__=='__main__':
    assert __debug__
    for f in sorted(HERE.glob('eight-*/'))+sorted(HERE.glob('mixed-*/'))+sorted(HERE.glob('wide-*/')):validate(f)
