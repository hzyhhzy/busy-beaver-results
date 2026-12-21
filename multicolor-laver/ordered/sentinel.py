"""Three-state Laver table machine with a moving left boundary."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-5)+[2,1,2]

def check_ports(t, spec):
    q = spec['roles']
    assert (spec['states'],spec['symbols'],spec['implicit']) == (3,10,4)
    assert q == {a:i for i,r in enumerate(['A U ud pop','D L done ret','P R check entry fix rd'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(['0','1 B','2','H','S','T','Y','Z0 d e1 gx','Z1 d1 x','c3 first'],0) for a in r.split()}
    assert spec['ports'] == dict(j=0,L=1,leftWin=4,local1=12,local2=7,lin=9,lout=4,delta=0,bcnt=0)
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
    A,B,C = range(1,4)
    check(A,1,8,1,A)
    window(A,1,'62',3,A,2,'06')
    window(A,1,'82',3,B,2,'97')
    check(B,1,8,1,B)
    check(B,2,9,-1,A)
    check(B,3,1,1,0)
    check(A,8,7,-1,A)
    check(A,7,2,-1,A)
    check(A,9,4,-1,A)
    check(A,6,8,1,C)
    check(A,0,8,1,C)
    check(C,7,8,1,C)
    window(C,1,'84',2,C,1,'92')
    check(C,2,7,1,C)
    check(C,1,7,-1,A)
    check(C,9,7,-1,A)
    check(C,3,3,-1,B)
    check(B,7,2,-1,B)
    check(B,8,1,-1,B)
    check(B,9,2,-1,B)
    check(B,0,6,1,A)
    window(A,3,'88830000000',12,B,-1,'11154230000')
    window(B,6,'0000006',9,C,7,'0000888')
    window(C,4,'888854230000000',7,B,-1,'111121230000000')
    window(B,0,'0111',4,A,4,'6888')
    assert used == set(t), set(t)-used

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
    for j,s,h,m in run(t,q['A'],[6]+w+[3],24*(len(w)+8)**2,start=1):
        if not s:
            assert target is None and j == len(w)+3 and h == len(w)+2
            p = w.index(2)
            assert m == tape([6]+[8]*(p-1)+[9,7]+[8]*(len(w)-p-1)+[1])
            return j,h
        if j and target is not None and s == q['A'] and m == tape([6]+target+[3],h-1):
            if expected is not None: assert j == expected,(w,j,expected)
            return j,h-1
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
        print(f.name,code,-q['A'],3,*(''.join(map(str,[6]+initial(w)+[3])) for w in (8,16,32)))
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
        assert (i,s,k,m) == (j,q['A'],h+1,tape([6]+initial(w)+[3],h))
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
    validate(HERE/'sentinel-3x10')
