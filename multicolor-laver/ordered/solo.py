"""Five states, five symbols. Exact retry-to-retry timing at widths 3*2^n."""
from functools import lru_cache
from itertools import product
from verify import run, tape, read, HERE

def entry(w):
    # E is on the 3 between the two 4s, just after processing the second marker.
    return [2]+[3]*(w-6)+[4,3,4,1,1]

def after(t,s,w,n,start=0):
    for j,state,h,m in run(t,s,w,n,start=start):
        pass
    assert j == n
    return state,h,m

def check_rules(t,spec):
    assert (spec['states'],spec['symbols'],spec['implicit']) == (5,5,2)
    assert spec['roles'] == {a:i for i,r in enumerate(
        ['A R end fix','C ret','L M','P','U'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(
        ['0 B H Y','1 d','2 edge stop','J S j0 x','cursor e1 first probe']) for a in r.split()}
    assert spec['ports'] == dict(left=1,stages=[12])
    seen = set()
    def check(s,r,w,d,u):
        assert t[s,r] == (w,d,u)
        seen.add((s,r))
    A,B,C,D,E = range(1,6)
    check(C,1,0,1,A)
    check(C,2,0,1,C)
    check(A,1,3,1,A)
    check(A,2,4,-1,E)
    check(E,3,1,-1,E)
    check(E,0,2,1,D)
    check(D,1,3,1,D)
    check(D,4,4,1,A)
    check(A,0,2,-1,B)
    check(B,3,0,-1,B)
    check(B,4,1,1,0)
    check(E,2,1,-1,E)
    check(E,4,3,-1,E)
    check(D,3,3,-1,A)
    check(A,3,4,1,A)
    check(A,4,3,1,B)
    check(B,2,4,1,B)
    check(B,1,4,-1,E)
    check(B,0,0,-1,C)
    check(C,3,1,-1,C)
    check(C,4,2,-1,C)
    check(C,0,0,1,D)
    check(D,0,1,-1,E)
    a = [3,2,0,0,0]
    s,h = D,1
    for _ in range(spec['ports']['stages'][0]):
        assert 0 <= h < len(a)
        seen.add((s,a[h]))
        a[h],d,s = t[s,a[h]]
        h += d
    assert (s,h,a) == (E,1,[4,3,4,1,1])
    assert seen == set(t)
    for w in range(8,97):
        assert after(t,C,[1]*(w-5)+[2,1,2,1,1],3*w-12)==(E,w-4,tape(entry(w)))

def one(t,w):
    m = w.count(1)
    W = m+2
    nums = [2+w[i:].count(1) for i,x in enumerate(w) if x==2]
    A,B,C,D,E = range(1,6)
    if not nums:
        dt = 2*m*m+3*m+14
        assert after(t,C,w,dt) == (E,m,tape(entry(2*W),-m))
        return dt,-m
    if w[0]==2:
        assert after(t,C,w,1) == (C,1,tape(w[1:],1))
        return 1,1
    p = w.index(2)
    if len(nums)==1:
        dt = 2*W+p-1
        expected = [2]+[3]*(p-1)+[1]+[0]*(m-p)+[2]
        assert after(t,C,w,dt)==(0,p+1,tape(expected))
        return dt,p+1
    a,b,*tail = nums
    dt = (2*W+3)*b+2*p-2+2*sum(z-1 for z in tail)
    out = [1]*(p-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
    assert after(t,C,w,dt)==(C,2-b,tape(out,2-b)),(w,dt)
    return dt,2-b

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a==W:
            return b,0,1
        val,count,total = a+1,1,(2*W+3)*b+2*(W-a)-2
        for i in range(b-2,-1,-1):
            val,c,j = mul(val,a+1)
            count += c
            total += j+2*c*i*a
        return val,count,total
    return mul(5,4)

def validate(f,direct=False):
    t,spec = read(f)
    if direct:
        code = (f/'machine.txt').read_text().strip()
        print(f.name,code,4,2,*('2'+'3'*(w-6)+'4@3411' for w in (12,24)))
        return
    check_rules(t,spec)
    steps = count = 0
    for i in range(2,12):
        for digits in product((1,2),repeat=i):
            steps += one(t,list(digits)+[1,1])[0]
            count += 1
    trials = spec['blank_trials']
    assert [w for w,j,h in trials] == [6,12,24]
    for w,j,h in trials:
        if w==6:
            assert after(t,1,[],j)==(3,h,tape([1]*4,h))
        else:
            assert after(t,1,[],j)==(5,h+w-4,tape(entry(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        dt,dh = one(t,[1]*(w-2))
        if w==6:
            assert (j+dt,h+dh)==(j2,h2)
        else:
            result,c,duration = measured(w)
            assert result==w
            assert (j+duration-(3*w-12)+1+dt,h+2+dh)==(j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in [12,24,48,96,192]:
        y,c,dt = measured(w)
        assert y==w
        print('width',w,'full product steps',dt)

if __name__=='__main__':
    assert __debug__
    validate(HERE/'solo-5x5')
