"""Four omitted units. Cross-check each tape transformation and the time recursion."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-5)+[2,1,2]

def check_ports(t, spec):
    q = spec['roles']
    assert spec['states'] == 7 and spec['symbols'] == spec['implicit'] == 4
    assert spec['inks'] == dict(x=3,gx=3,d=3,e1=1,d1=2,H=0,Y=2,B=1,Z0=3,Z1=3)
    assert spec['ports'] == dict(L=1,j=2,local1=8,local2=10,leftWin=5)
    used = set()
    def check(src,c,w,d,dst):
        op = q[src],c
        assert t[op] == (w,d,q[dst] if dst else 0), (src,c,t[op])
        used.add(op)
    def window(src,p,a,dst,b,steps):
        a = list(a)
        for _ in range(steps):
            assert 0 <= p < len(a)
            used.add((qsrc:=q[src] if isinstance(src,str) else src,a[p]))
            a[p],d,src = t[qsrc,a[p]]
            p += d
        assert (p,src,a) == (-1,q[dst],b)
    check('M',2,0,1,'M')
    check('M',1,2,1,'A')
    check('A',1,3,1,'A')
    check('A',2,1,1,'D')
    check('D',1,2,1,'D')
    check('D',0,1,1,None)
    check('D',2,1,-1,'U')
    check('R',2,1,1,'R')
    check('R',3,2,1,'R')
    check('R',1,3,-1,'U')
    check('R',0,0,-1,'L')
    for a,b in [(1,2),(2,3),(3,3)]:
        check('U',a,b,-1,'U')
    check('U',0,3,1,'P')
    check('P',3,3,1,'P')
    check('P',2,2,-1,'fix')
    check('fix',3,1,1,'R')
    check('L',1,2,-1,'L')
    check('L',2,1,-1,'L')
    check('L',3,2,-1,'W')
    check('W',3,1,-1,'W')
    check('W',0,0,1,'M')
    window('A',3,[3]*3+[0]*3,'ret',[1]*5+[0],8)
    check('ret',3,1,-1,'ret')
    check('ret',2,1,-1,'re0')
    check('re0',0,3,1,'rd')
    check('rd',1,3,-1,'ud')
    check('ud',3,3,-1,'ud')
    check('ud',0,3,1,'rd')
    check('rd',3,3,1,'rd')
    window('rd',5,[3]*5+[0]*2,'done',[1,1,1,2,1,2,0],10)
    check('done',3,1,-1,'done')
    check('done',0,0,1,'M')
    assert used == set(t)

def one(t,spec,w):
    W = w.count(1)+4
    q = spec['roles']
    nums = [4+w[i:].count(1) for i,v in enumerate(w) if v == 2]
    expected = None
    if not nums:
        target = initial(W*2)
    elif w[0] == 2:
        target,expected = w[1:],1
    elif len(nums) == 1:
        target = None
    else:
        a,b,*rest = nums
        target = [1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        expected = 2*W+(b-2)*(2*W-1)+2*sum(x-3 for x in rest)
    for j,s,h,m in run(t,q['M'],w,24*(len(w)+8)**2):
        if not s:
            assert target is None and j == h == len(w)+1
            p = w.index(2)
            assert m == tape([2]+[3]*(p-1)+[1]+[2]*(len(w)-p-1)+[1])
            return j,h
        if j and target is not None and s == q['M'] and m == tape(target,h):
            if expected is not None: assert j == expected,(w,j,expected)
            return j,h
    raise AssertionError(('rewrite',w))

@lru_cache(None)
def measured(W):
    @lru_cache(None)
    def mul(a,b):
        if a == W: return b,0,1
        y,count,total = a+1,1,2*W+(b-2)*(2*W-1)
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
        print(f.name,code,q['M']-1,3,*(''.join(map(str,initial(w)+[0])) for w in (8,16,32)))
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
        assert (i,s,k,m) == (j,q['M'],h,tape(initial(w),h))
    for (w,j,h),(_,j2,h2) in zip(trials,trials[1:]):
        result,c,duration = measured(w)
        assert result == w
        dt,dh = one(t,spec,[1]*(w-4))
        assert (j+duration+1+dt,h+2+dh) == (j2,h2)
    print(f.name,'rules',len(t),'short words / steps',count,steps,'blank',[j for w,j,h in trials])
    for w in [8,16,32,64,128,256]:
        y,c,dt = measured(w)
        assert y == w
        print('width',w,'product steps',dt)

if __name__ == '__main__':
    assert __debug__
    validate(HERE/'shift-7x4')
