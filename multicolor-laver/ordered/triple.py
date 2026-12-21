"""Seven states, four symbols. Check the 3*2^n recurrence starting with n=2."""
from functools import lru_cache
from itertools import product
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-6)+[2]*8+[1]*3

def trial_word(w):
    return [3]+([2]*3 if w==6 else initial(w))

def check_ports(t, spec):
    q = spec['roles']
    assert (spec['states'],spec['symbols'],spec['implicit']) == (7,4,3)
    assert q == {a:i for i,r in enumerate(['A','D','L ret','P end p pop','R fix','U ud','check entry'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(['0 H','1 T e1 first','2 S d1 x z1','Y d ell gx z0'],0) for a in r.split()}
    assert spec['ports'] == dict(left=6,stages=[11,71,27,29])
    used = set()
    def check(source,r,w,d,target):
        op = source,r
        assert t[op] == (w,d,target)
        used.add(op)
    def window(s,h,w,steps,st,pos,out):
        a = list(map(int,w))
        for _ in range(steps):
            assert 0 <= h < len(a)
            used.add((s,a[h]))
            a[h],d,s = t[s,a[h]]
            h += d
        assert (s,h,a) == (st,pos,list(map(int,out)))
    A,B,C,D,E,F,G = range(1,8)
    check(A,1,2,1,A)
    window(A,1,'32',3,A,2,'03')
    window(A,1,'22',3,B,2,'11')
    check(B,1,2,1,B)
    check(B,0,1,1,0)
    check(B,2,3,-1,F)
    check(F,1,2,-1,F)
    check(F,2,3,-1,F)
    check(F,3,2,1,D)
    check(F,0,2,1,D)
    check(D,3,2,1,D)
    window(D,1,'22',2,E,1,'12')
    check(E,2,1,1,E)
    check(E,3,2,1,E)
    check(E,1,3,-1,F)
    check(E,0,0,-1,C)
    check(C,1,2,-1,C)
    check(C,2,1,-1,C)
    check(C,0,3,1,A)
    check(A,0,0,-1,C)
    check(C,3,3,-1,F)
    check(D,1,3,1,A)
    w = '222222'
    for i,(dt,target) in enumerate(zip(spec['ports']['stages'],(
        '11111233','3333222222331','3332222222333','1122222222111'))):
        window([D,A,D,D][i],0 if i else 6,w.ljust(18,'0'),
               dt,[C,F,F,C][i],-1,target.ljust(18,'0'))
        w = target
    for j,s,h,m in run(t,1,[],151):
        if j<151:used.add((s,m.get(h,0)))
    assert used == set(t), set(t)-used

def one(t,spec,w):
    W = w.count(1)+3
    q = spec['roles']
    nums = [3+w[i:].count(1) for i,v in enumerate(w) if v == 2]
    expected = None
    if not nums:
        target = initial(W*2)
        l = W-3
        expected=3*l*l+22*l+122
    elif w[0] == 2:
        target,expected = w[1:],3
    elif len(nums) == 1:
        target = None
    else:
        a,b,*rest = nums
        target = [1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        expected = (2*W+1)*(b-1)+1+2*sum(x-2 for x in rest)
    for j,s,h,m in run(t,q['A'],[3]+w,24*(len(w)+8)**2,start=1):
        if not s:
            assert target is None and j == len(w)+3 and h == len(w)+2
            p = w.index(2)
            assert m == tape([3]+[2]*(p-1)+[1,1]+[2]*(len(w)-p-1)+[1])
            return j,h
        if j and target is not None and s == q['A'] and m == tape([3]+target,h-1):
            assert j==expected,(w,j,expected)
            assert h-1==(-l-4 if not nums else 1 if w[0]==2 else 2-nums[1])
            return j,h-1
    raise AssertionError(('rewrite',w))

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a == W: return b,0,3
        y,count,total = a+1,1,(2*W+1)*(b-1)+1
        for i in range(b-2,-1,-1):
            y,c,t = mul(y,a+1)
            count += c
            total += t + 2*c*i*(a-1)
        return y,count,total
    y,count,total=6,0,0
    for i in range(6,-1,-1):
        y,c,t=mul(y,6)
        count+=c
        total+=t+2*c*i*4
    return y,count,total

def validate(f,direct=False):
    t,spec = read(f)
    q = spec['roles']
    if direct:
        code = (f/'machine.txt').read_text().strip()
        print(f.name,code,0,3,'3222@0',*('3@'+''.join(map(str,initial(w))) for w in (12,24)))
        return
    check_ports(t,spec)
    count = steps = 0
    for i in range(2,12):
        for digits in product((1,2),repeat=i):
            steps += one(t,spec,list(digits)+[1])[0]
            count += 1
    trials = spec['blank_trials']
    assert [w for w,j,h in trials] == [6,12,24]
    for w,j,h in trials:
        for i,s,k,m in run(t,1,[],j): pass
        assert (i,s,k,m) == (j,q['A'],h+(4 if w==6 else 1),tape(trial_word(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        dt,dh = one(t,spec,[1]*(w-3))
        if w==6:
            assert (j+dt-3,h+dh) == (j2,h2)
        else:
            result,c,duration = measured(w)
            assert result == w
            assert (j+duration+3+dt,h+8+dh) == (j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in [12,24,48,96,192]:
        y,c,dt = measured(w)
        assert y == w
        print('width',w,'product steps',dt)

if __name__ == '__main__':
    assert __debug__
    validate(HERE/'triple-7x4')
