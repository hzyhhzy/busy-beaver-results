"""Four states, seven symbols, direct expansion of 5*8."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-6)+[2]*8+[1]*4

def trial_word(w):
    return [5]+([1]*6 if w==8 else initial(w))+[3]

def check_ports(t, spec):
    q = spec['roles']
    assert (spec['states'],spec['symbols'],spec['implicit']) == (4,7,2)
    assert q == {a:i for i,r in enumerate(['P rd','D L done ret pop','A U ud','R check entry fix'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(['0 T','1 B','2','H','S Z1 d1 x','Y','Z0 d e1 gx'],0) for a in r.split()}
    assert spec['ports'] == dict(left=5,init=22,tail=[6,19,21,23,25,27])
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
    A,B,C,D = range(1,5)
    check(C,1,4,1,C)
    window(C,1,'52',3,C,2,'05')
    window(C,1,'42',3,B,2,'66')
    check(B,1,4,1,B)
    check(B,2,4,1,D)
    check(B,3,1,1,0)
    check(C,4,6,-1,C)
    check(C,6,4,-1,C)
    check(C,5,4,1,A)
    check(C,0,4,1,A)
    check(A,6,4,1,A)
    window(A,1,'44',2,D,1,'64')
    check(D,2,6,1,D)
    check(D,4,6,1,D)
    check(D,6,4,1,D)
    check(D,1,6,-1,C)
    check(D,3,3,-1,B)
    check(B,4,1,-1,B)
    check(B,6,2,-1,B)
    check(B,0,5,1,C)
    window(C,1,'43000000',22,B,-1,'22211113')
    check(B,5,0,1,A)
    check(A,1,6,-1,C)
    check(A,2,6,-1,B)
    w='4444462211113'
    for i,(dt,target) in enumerate(zip(spec['ports']['tail'],(
        '6666642211113','6666444461113','6664444466113','6644444466613','6444444466663','2222222211113'))):
        window(A if i else C,0 if i else 5,w.ljust(18,'0'),
               dt,B if i==5 else C,-1,target.ljust(18,'0'))
        w=target
    for j,s,h,m in run(t,1,[],32):
        if j<32:used.add((s,m.get(h,0)))
    assert used == set(t), set(t)-used

def one(t,spec,w):
    W = w.count(1)+2
    q = spec['roles']
    nums = [2+w[i:].count(1) for i,v in enumerate(w) if v == 2]
    expected = None
    if not nums:
        target = initial(W*2)
        l = W-2
        expected=2*l*l+25*l+96
    elif w[0] == 2:
        target,expected = w[1:],3
    elif len(nums) == 1:
        target = None
    else:
        a,b,*rest = nums
        target = [1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        expected = 2*W+4+(b-2)*(2*W+3)+2*sum(x-1 for x in rest)
    for j,s,h,m in run(t,q['A'],[5]+w+[3],24*(len(w)+8)**2,start=1):
        if not s:
            assert target is None and j == len(w)+3 and h == len(w)+2
            p = w.index(2)
            assert m == tape([5]+[4]*(p-1)+[6,6]+[4]*(len(w)-p-1)+[1])
            return j,h
        if j and target is not None and s == q['A'] and m == tape([5]+target+[3],h-1):
            assert j==expected,(w,j,expected)
            if not nums:assert h-1==-l-4
            return j,h-1
    raise AssertionError(('rewrite',w))

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a == W: return b,0,3
        y,count,total = a+1,1,2*W+4+(b-2)*(2*W+3)
        for i in range(b-2,-1,-1):
            y,c,t = mul(y,a+1)
            count += c
            total += t + 2*c*i*a
        return y,count,total
    y,count,total=6,0,0
    for i in range(6,-1,-1):
        y,c,t=mul(y,6)
        count+=c
        total+=t+2*c*i*5
    return y,count,total

def validate(f,direct=False):
    t,spec = read(f)
    q = spec['roles']
    if direct:
        code = (f/'machine.txt').read_text().strip()
        print(f.name,code,-q['A'],3,*(''.join(map(str,trial_word(w))) for w in (8,16,32)))
        return
    check_ports(t,spec)
    count = steps = 0
    for i in range(3,12):
        for digits in product((1,2),repeat=i):
            steps += one(t,spec,list(digits)+[1])[0]
            count += 1
    trials = spec['blank_trials']
    assert [w for w,j,h in trials] == [8,16,32]
    for w,j,h in trials[:2]:
        for i,s,k,m in run(t,1,[],j): pass
        assert (i,s,k,m) == (j,q['A'],h+1,tape(trial_word(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        result,c,duration = measured(w)
        assert result == w
        if w==8:duration=0
        dt,dh = one(t,spec,[1]*(w-2))
        assert (j+duration+(3 if w>8 else 0)+dt,h+(8 if w>8 else 0)+dh) == (j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in [8,16,32,64,128,256]:
        y,c,dt = measured(w)
        assert y == w
        print('width',w,'product steps',dt)

if __name__ == '__main__':
    assert __debug__
    validate(HERE/'pair-4x7')
