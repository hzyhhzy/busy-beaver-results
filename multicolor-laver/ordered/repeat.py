"""Four-state Laver table machine with one self-product."""
from functools import lru_cache
from itertools import product
from pathlib import Path
from verify import run, tape, read, HERE

def initial(w):
    return [1]*(w-5)+[2,1,2]

def check_ports(t, spec):
    q = spec['roles']
    assert (spec['states'],spec['symbols'],spec['implicit']) == (4,8,4)
    assert q == {a:i for i,r in enumerate(['A check fix pop testK','D U ud','L P done rd ret','R backK entry mkFlag'],1) for a in r.split()}
    assert spec['inks'] == {a:i for i,r in enumerate(['0','1 B c3','2','FRESH T','H preH','Y Z0 d gx','Z1 d1 x','e1 flag'],0) for a in r.split()}
    assert spec['ports'] == dict(j=2,L=-1,leftWin=5,local1=20,local2=16,lin=1,lout=4,delta=0,bcnt=0)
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
    window(A,1,'52',3,A,2,'05')
    window(A,1,'62',3,B,2,'73')
    check(B,1,6,1,B)
    check(B,2,1,-1,B)
    window(B,0,'400',5,C,-1,'147')
    window(B,0,'47',2,0,2,'61')
    check(B,6,5,-1,B)
    check(B,7,2,-1,B)
    check(B,3,2,-1,B)
    check(B,5,6,1,C)
    check(B,0,6,1,C)
    check(C,5,6,1,C)
    window(C,1,'62',2,D,1,'72')
    check(D,2,7,1,D)
    check(D,5,6,1,D)
    check(D,1,5,-1,B)
    check(D,4,4,-1,C)
    check(C,7,2,-1,C)
    check(C,6,1,-1,C)
    check(C,3,2,-1,B)
    check(C,0,5,1,A)
    window(A,3,'66640000000',16,C,-1,'11111270000')
    window(A,3,'66647000000',20,C,-1,'11111270000')
    window(C,6,'0000005',1,C,7,'0000006')
    check(C,1,5,-1,B)
    window(C,5,'66666270000000',16,C,-1,'11121240000000')
    window(C,0,'0111',4,A,4,'5666')
    assert used == set(t), set(t)-used

def one(t,spec,w,flag=False):
    W = w.count(1)+4
    q = spec['roles']
    nums = [4+w[i:].count(1) for i,v in enumerate(w) if v == 2]
    expected = None
    marked = flag
    if not nums:
        target = initial(W*2)
        marked = False
    elif w[0] == 2:
        target,expected = w[1:],3
    elif len(nums) == 1:
        if flag: target = None
        else:
            x = nums[0]
            target = [1]*(W-x-1)+[2]*x+[1]*(x-3)
            marked = True
    else:
        a,b,*rest = nums
        target = [1]*(W-a-1)+[2]*b+[1]*(a-b+1)+w[W-b+2:]
        expected = 2*W+2+(b-2)*(2*W-1)+2*sum(x-3 for x in rest)
    for j,s,h,m in run(t,q['A'],[5]+w+[4]+[7]*flag,24*(len(w)+8)**2,start=1):
        if not s:
            assert target is None and j == len(w)+4 and h == len(w)+3
            p = w.index(2)
            assert m == tape([5]+[6]*(p-1)+[7,3]+[6]*(len(w)-p)+[1])
            return j,h
        if j and target is not None and s == q['A'] and m == tape([5]+target+[4]+[7]*marked,h-1):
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
        print(f.name,code,-q['A'],3,*(''.join(map(str,[5]+initial(w)+[4])) for w in (8,16,32)))
        return
    check_ports(t,spec)
    count = steps = 0
    for i in range(4,13):
        for digits in product((1,2),repeat=i):
            for flag in (False,True):
                steps += one(t,spec,list(digits),flag)[0]
                count += 1
    for x,duration in ((4,1773),(5,1110),(6,617),(7,265)):
        root = [5]+[1]*(8-x)+[2]+[1]*(x-4)+[4]
        for i,s,h,m in run(t,q['A'],root,3000,start=1):
            if s == 0:
                assert x == 5
                break
            if s == q['A'] and m == tape([5]+initial(16)+[4],h-1):
                assert x != 5
                break
        else: raise AssertionError(x)
        assert i == duration
    trials = spec['blank_trials']
    assert [w for w,j,h in trials] == [8,16,32]
    for w,j,h in trials[:2]:
        for i,s,k,m in run(t,1,[],j): pass
        assert (i,s,k,m) == (j,q['A'],h+1,tape([5]+initial(w)+[4],h))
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
    validate(HERE/'repeat-4x8')
