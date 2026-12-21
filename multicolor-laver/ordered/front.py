"""Four-state arithmetic with a left test on the first mark."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-5)+[2,1,2]

def check_ports(t, spec):
    q = spec['roles']
    assert (spec['states'],spec['symbols'],spec['implicit']) == (4,7,4)
    assert q == {a:i for i,r in enumerate(['A U ud','D L done','P pop rd ret','R check entry fix'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(['0','1 c3','2 S','B H','T','Z0 d e1 gx','Z1 d1 x'],0) for a in r.split()}
    assert spec['ports'] == dict(j=1,L=2,leftWin=4,local1=16,local2=11,lin=24,lout=4,delta=0)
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
    check(A,1,6,1,A)
    window(A,1,'02',3,A,2,'00')
    window(A,1,'62',3,B,2,'55')
    check(B,1,6,1,B)
    check(B,2,1,-1,A)
    check(B,3,1,1,0)
    check(A,6,5,-1,A)
    check(A,5,2,-1,A)
    check(A,0,6,1,C)
    check(C,5,6,1,C)
    window(C,1,'62',2,D,1,'52')
    check(D,2,5,1,D)
    check(D,5,6,1,D)
    check(D,1,5,-1,A)
    check(D,3,3,-1,B)
    check(B,5,2,-1,B)
    check(B,6,1,-1,B)
    check(B,0,0,1,A)
    window(A,3,'66630000000',16,C,-1,'33331230000')
    check(C,6,3,-1,C)
    window(C,6,'00000063',24,C,8,'00666666')
    check(C,3,5,-1,A)
    window(C,4,'66661230000',11,B,-1,'11121230000')
    window(B,0,'0111',4,A,4,'0666')
    assert used == set(t)

def one(t,spec,w):
    W = w.count(1)+4
    q = spec['roles']
    nums = [4+w[i:].count(1) for i,v in enumerate(w) if v == 2]
    expected = None
    if not nums:
        target = initial(W*2)
    elif w[0] == 2:
        target,expected = w[1:],3
    elif len(nums) == 1:
        target = None
    else:
        a,b,*rest = nums
        target = [1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        expected = 2*W+2+(b-2)*(2*W-1)+2*sum(x-3 for x in rest)
    for j,s,h,m in run(t,q['A'],w+[3],24*(len(w)+8)**2):
        if not s:
            assert target is None and j == len(w)+3 and h == len(w)+1
            p = w.index(2)
            assert m == tape([6]*(p-1)+[5,5]+[6]*(len(w)-p-1)+[1])
            return j,h
        if j and target is not None and s == q['A'] and m == tape(target+[3],h):
            if expected is not None: assert j == expected,(w,j,expected)
            return j,h
    raise AssertionError(('rewrite',w))

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a == W: return b,0,3
        y,count,total = a+1,1,2*W+2+(b-2)*(2*W-1)
        for i in range(b-2,-1,-1):
            y,c,t = mul(y,a+1)
            count += c
            total += t + 2*c*i*(a-2)
        return y,count,total
    return mul(5,4)

def validate(f,direct=False):
    t,spec = read(f)
    q = spec['roles']
    if direct:
        code = (f/'machine.txt').read_text().strip()
        print(f.name,code,q['A']-1,3,*(''.join(map(str,initial(w)+[3])) for w in (8,16,32)))
        return
    check_ports(t,spec)
    count = steps = 0
    for i in range(4,13):
        for digits in product((1,2),repeat=i):
            steps += one(t,spec,list(digits))[0]
            count += 1
    trials = spec['blank_trials']
    assert [w for w,j,h in trials] == [8,16,32]
    for w,j,h in trials[:2]:
        for i,s,k,m in run(t,1,[],j): pass
        assert (i,s,k,m) == (j,q['A'],h,tape(initial(w)+[3],h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        result,c,duration = measured(w)
        assert result == w
        dt,dh = one(t,spec,[1]*(w-4))
        assert (j+duration+3+dt,h+2+dh) == (j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in [8,16,32,64,128,256]:
        y,c,dt = measured(w)
        assert y == w
        print('width',w,'product steps',dt)

if __name__ == '__main__':
    assert __debug__
    validate(HERE/'front-4x7')
