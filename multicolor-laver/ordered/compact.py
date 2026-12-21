"""Three states, nine symbols, local equivalence at the retry suffix."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-5)+[3,5,1]

def check_ports(t, spec):
    q = spec['roles']
    assert (spec['states'],spec['symbols'],spec['implicit']) == (3,9,4)
    assert q == {a:i for i,r in enumerate(['P R check entry fix rd','D L done ret','A U ud pop'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(['0','1 B c3','2','H','S e1','T','Y','Z0 d first gx','Z1 d1 x'],0) for a in r.split()}
    assert spec['ports'] == dict(j=0,L=1,leftWin=4,local1=12,local2=5,lin=11,lout=4,delta=0,bcnt=0,suffix='3513')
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
    check(C,1,8,1,C)
    window(C,1,'62',3,C,2,'06')
    window(C,1,'82',3,B,2,'74')
    check(B,1,8,1,B)
    check(B,2,1,-1,C)
    check(B,3,1,1,0)
    check(C,8,7,-1,C)
    check(C,4,2,-1,C)
    check(C,7,4,-1,C)
    check(C,6,8,1,A)
    check(C,0,8,1,A)
    check(A,7,8,1,A)
    window(A,1,'84',2,A,1,'72')
    check(A,2,4,1,A)
    check(A,1,7,-1,C)
    check(A,3,3,-1,B)
    check(B,4,2,-1,B)
    check(B,8,1,-1,B)
    check(B,7,2,-1,B)
    check(B,0,6,1,C)
    window(C,3,'88830000000',12,B,-1,'11135130000')
    window(B,6,'0000006',11,A,7,'0000888')
    window(A,4,'888835130000000',5,B,-1,'111135130000000')
    window(B,0,'0111',4,C,4,'6888')
    for suffix in ('83513','82123'):
        window(C,1,suffix,6,C,1,'74713')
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
            assert m == tape([6]+[8]*(p-1)+[7,4]+[8]*(len(w)-p-1)+[1])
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
    for i,s,h,m in run(t,1,[],75): pass
    assert (i,s,h,m)==(75,q['A'],-5,tape([6,1,1,2,2,2,2,1,1,3],-6))
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in [8,16,32,64,128,256]:
        y,c,dt = measured(w)
        assert y == w
        print('width',w,'product steps',dt)

if __name__ == '__main__':
    assert __debug__
    validate(HERE/'compact-3x9')
