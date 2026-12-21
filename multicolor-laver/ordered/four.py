"""Machine with ten states and three symbols. Checks are independent of the search."""
from functools import lru_cache
from itertools import product
from verify import run, tape, read, HERE

def root(w):
    return [1]*(w-6)+[2]*4+[1]*4

def verify_rules(t,spec):
    A,B,C,D,E,F,G,H,I,J = range(1,11)
    assert (spec['states'],spec['symbols'],spec['implicit']) == (10,3,2)
    assert spec['roles'] == dict(A=A,D=B,F=C,L=D,M=E,P=F,skip=F,R=G,U=H,fix=I)
    assert spec['inks'] == {a:i for i,g in enumerate(['0 H d gx','1 d1 x','2 e1']) for a in g.split()}
    assert spec['ports'] == dict(stages=[15,19,15,17,19],left=5)
    used = set()
    def check(s,r,w,d,u):
        assert t[s,r] == (w,d,u)
        used.add((s,r))
    check(E,1,1,1,A)
    check(E,2,0,1,E)
    check(A,1,1,1,A)
    check(A,2,2,1,B)
    check(B,1,1,1,B)
    check(B,0,1,1,0)
    check(B,2,1,-1,H)
    check(H,1,0,-1,H)
    check(H,2,2,-1,H)
    check(H,0,1,1,F)
    check(F,0,1,1,F)
    check(F,2,2,-1,I)
    check(I,1,2,1,G)
    check(G,2,2,1,G)
    check(G,0,1,1,G)
    check(G,1,1,1,C)
    check(C,2,2,1,C)
    check(C,1,1,-1,H)
    check(C,0,0,-1,D)
    check(D,1,1,-1,D)
    check(D,2,2,-1,D)
    check(D,0,0,1,F)
    check(F,1,0,1,E)
    check(A,0,0,-1,J)
    check(J,1,1,-1,J)
    check(J,0,1,1,C)
    # Whenever H walks off the left, the exterior 1-run grows by one.
    # It returns to the window in state F.
    w = [1]*5+[0]*11
    h,s = 6,E
    for k,(limit,target) in enumerate(zip(spec['ports']['stages'],(
            '000010110','000201110','002200110','022200010','222211110'))):
        for _ in range(limit):
            assert 0 <= h < len(w)
            used.add((s,w[h]))
            w[h],dir,s = t[s,w[h]]
            h += dir
        assert h == -1 and s == (D if k==4 else H)
        assert w == list(map(int,target.ljust(len(w),'0')))
        s,h = F,0
    assert used == set(t), set(t)-used

def step(t,w):
    W = w.count(1)+2
    values = [2+w[i:].count(1) for i,x in enumerate(w) if x==2]
    if not values:
        target,elapsed,offset = root(2*W),3*(W-2)**2+24*(W-2)+62,-W-2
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
            assert m == tape(w+[1])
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
    y,c,dt = mul(5,4)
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
            steps += step(t,w)[0]
            count += 1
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
    validate(HERE/'four-10x3')
