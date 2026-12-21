"""Machine with nine states and three symbols. Checks are independent of the search."""
from functools import lru_cache
from itertools import product
from verify import run, tape, read, HERE

def root(w):
    return [1]*(w-7)+[2]*4+[1]*5

def verify_rules(t,spec):
    A,B,C,D,E,F,G,H,I = range(1,10)
    assert (spec['states'],spec['symbols'],spec['implicit']) == (9,3,2)
    assert spec['roles'] == dict(A=A,D=B,F=C,L=D,M=E,P=F,skip=I,R=G,U=H,fix=G)
    assert spec['inks'] == {a:i for i,g in enumerate(['0 H d gx','1 e1','2 d1 x Y']) for a in g.split()}
    assert spec['ports'] == dict(stages=[22,17,19,21],left=5)
    used = set()
    def check(s,r,w,d,u):
        assert t[s,r] == (w,d,u)
        used.add((s,r))
    check(E,1,2,1,A)
    check(E,2,0,1,E)
    check(A,1,2,1,A)
    check(A,2,1,1,B)
    check(B,1,2,1,B)
    check(B,0,1,1,0)
    check(B,2,1,-1,H)
    check(H,1,2,-1,H)
    check(H,2,0,-1,H)
    check(H,0,2,1,F)
    check(F,0,2,1,F)
    check(F,2,2,-1,G)
    check(G,2,1,1,G)
    check(G,0,2,1,G)
    check(G,1,2,1,C)
    check(C,2,1,1,C)
    check(C,1,1,-1,H)
    check(C,0,0,-1,D)
    check(D,1,2,-1,D)
    check(D,2,1,-1,D)
    check(D,0,0,1,I)
    check(I,1,0,1,E)
    # A reverses and adds an extra 1. I converts the right block.
    # I0, G0, G0, G1, C1, H2, H2, H2 dispatch the long H/F excursion.
    check(A,0,1,-1,I)
    check(I,2,1,-1,I)
    check(I,0,0,-1,G)
    check(F,1,0,1,I)
    # Whenever H walks off the left, the exterior 2-run grows by one.
    # It returns to the window in state F.
    w = [2]*5+[0]*11
    h,s = 7,E
    for k,(limit,target) in enumerate(zip(spec['ports']['stages'],(
            '000200111','002200011','022200001','222211111'))):
        for _ in range(limit):
            assert 0 <= h < len(w)
            used.add((s,w[h]))
            w[h],dir,s = t[s,w[h]]
            h += dir
        assert h == -1 and s == (D if k==3 else H)
        assert w == list(map(int,target.ljust(len(w),'0')))
        s,h = F,0
    assert used == set(t), set(t)-used

def step(t,w):
    W = w.count(1)+2
    values = [2+w[i:].count(1) for i,x in enumerate(w) if x==2]
    if not values:
        m=W-2
        assert m>=6 and m%2==0
        target,elapsed,offset = root(2*W),(3*m*m+41*m)//2+58,-m//2-4
    elif w[0] == 2:
        target,elapsed,offset = w[1:],1,1
    elif len(values)==1:
        target = None
    else:
        a,b,*tail = values
        target = [1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        elapsed = (2*W+3)*b + 2*sum(z-1 for z in tail)
        offset = 2-b
    for j,s,h,m in run(t,5,w,20*(len(w)+5)**2):
        if not s:
            assert target is None and j==len(w)+1 and h==len(w)+1
            assert m == tape([3-c for c in w]+[1])
            return j,h
        if j and target is not None and s==5 and m==tape(target,h):
            assert (j,h)==(elapsed,offset),(w,j,h,elapsed,offset)
            return j,h
    raise AssertionError(w)

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a==W: return b,0,1
        y,c,dt = a+1,1,(2*W+3)*b
        for i in range(b-2,-1,-1):
            y,k,j = mul(y,a+1)
            c += k
            dt += j+2*k*i*a
        return y,c,dt
    y,c,dt = mul(6,4)
    return y,c,dt-4*(2*W+3)

def validate(f,direct=False):
    t,spec = read(f)
    if direct:
        print(f.name,(f/'machine.txt').read_text().strip(),4,3,
              *(''.join(map(str,root(w))) for w in (8,16,32)))
        return
    verify_rules(t,spec)
    count = steps = 0
    for i in range(4,13):
        for seq in product((1,2),repeat=i-2):
            w = list(seq)+[1,1]
            if 2 not in w and (len(w)%2 or len(w)<6):continue
            steps += step(t,w)[0]
            count += 1
    for m in range(6,100,2): step(t,[1]*m)
    trials = spec['blank_trials']
    assert [w for w,j,h in trials] == [8,16,32]
    for w,j,h in trials[:2]:
        for i,s,k,m in run(t,1,[],j): pass
        assert (i,s,k,m)==(j,5,h,tape(root(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        x,c,dt = measured(w)
        assert x==w
        dur,dh = step(t,[1]*(w-2))
        assert (j+dt+1+dur,h+4+dh)==(j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in (8,16,32,64,128,256):
        y,c,dt=measured(w)
        assert y==w
        print('width',w,'product steps',dt)
if __name__=='__main__':
    assert __debug__
    validate(HERE/'seven-9x3')
