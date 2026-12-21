"""Finite Laver stacks with a fixed number W-2 of tape units."""
from functools import lru_cache
import itertools

def period_rows(W):
    rows = {}
    for a in range(W-1, 0, -1):
        x = [a+1]
        while x[-1] < W:
            row = rows[x[-1]]
            x.append(row[a % len(row)])
        rows[a] = x
    return rows
def enc(W,stack,base=2):
    last=W;s=''
    for a in stack:
        assert base<=a<=last
        s+='1'*(last-a)+'2';last=a
    return s+'1'*(last-base)
def dec(W,w,base=2):
    stack=[];j=W
    for a in w:
        if a=='1':j-=1
        elif a=='2':stack.append(j)
        else:raise ValueError(a)
    assert j==base
    return stack
def reduce(w):
    if w.startswith('2'):return w[1:]
    k=w.find('2')
    if k==-1:return 'RETRY'
    e=w.find('2',k+1)
    if e==-1:return 'HALT'
    suf=w[e+1:]
    return '1'*(k-1)+'2'*(2+suf.count('1'))+'1'*(e-k)+suf
def counted_trial(W, r=5, col=4):
    """Exact rewrite count by dynamic programming, without expanding the tree."""
    @lru_cache(None)
    def combine(a, b):
        if a==W:
            return b, 1
        # Expand [a,b] into b copies of a+1, then fold from the left.
        x, count = a+1, 1
        for _ in range(b-1):
            x, k = combine(x, a+1)
            count += k
        return x, count
    x, count = r+1, 0
    for _ in range(col-1):
        x, k = combine(x, r+1)
        count += k
    return x, count + int(x==W)

def micro():
    # M idle scans input, strips a leading 2 at p=0.
    # Color 1 = ruler unit, 2 = operand, 3 = ruler unit already processed in suffix.
    # B changes the last active unit to 2. D seeks the second 2.
    return {
     'M':['0RZ','1RA','0RM','.'],
     'A':['0RZ','1RA','2LB','.'],
     'B':['.','2RX','.','.'],
     'X':['.','.','2RD','.'],
     'D':['1R-','1RD','1RR','.'],
     'R':['0LL','3LU','2RR','3RR'],
     'U':['.','1LV','2LU','3LU'],
     'V':['.','1LV','2LT','.'],
     'T':['2RP','2LY','2LT','.'],
     'Y':['1RP','1LY','.','.'],
     'P':['.','1RP','2RQ','.'],
     'Q':['.','1RH','2RQ','.'],
     'H':['0LL','1RH','2RR','3RR'],
     'L':['.','1LV2','2LL','1LL'],
     'V2':['.','1LV2','2LT2','.'],
     'T2':['0RM','1LW','2LT2','.'],
     'W':['0RM','1LW','.','.'],
     'Z':['.','.','.','.']
    }
def sim(t,s,h,w,lim=50000):
    tape={i:int(c) for i,c in enumerate(w) if c!='0'}
    for i in range(lim+1):
        yield i,s,h,tape
        if s in ('-','Z'):return
        e=t[s][tape.get(h,0)]
        assert e!='.',(i,s,h,tape)
        if e[0]=='0':tape.pop(h,None)
        else:tape[h]=int(e[0])
        h+=1 if e[1]=='R' else -1;s=e[2:]
def one(t,w):
    for n,s,h,u in sim(t,'M',0,w):
        if n and s=='M':
            assert not u or h==min(u),(h,u)
            return ''.join(str(u[j]) for j in range(h,max(u,default=h-1)+1)),n
        if s=='-':return 'HALT',n
        if s=='Z':return 'RETRY',n
    raise ValueError(w)
def check(t,short=8):
    steps=tests=0
    for n in range(short+1):
        for s in itertools.product('12',repeat=n):
            w=''.join(s)
            got,k=one(t,w);exp=reduce(w)
            assert got==exp,(w,got,exp)
            tests+=1;steps+=k
    return tests,steps
def verify():
    tested=0
    for n in range(2,7):
        W=2**n;tab=period_rows(W)
        @lru_cache(None)
        def val(a,b):
            if a==W:return b
            s=a+1
            for j in range(1,b):s=val(s,a+1)
            return s
        for a in range(2,W+1):
            x=tab[a] if a<W else list(range(1,W+1))
            for b in range(2,a+1):
                w=enc(W,[a,b])
                z=dec(W,reduce(w))
                assert z==([b] if a==W else [a+1]*b)
                assert val(a,b)==x[(b-1)%len(x)],(a,b,val(a,b),x[(b-1)%len(x)])
                tested+=1
    print('finite',tested)
    print('bounded',check(micro(),11))
    for W in (8,16,32,64,128,256):
        x,cnt=counted_trial(W)
        assert x==W
        print('W',W,'result',x,'rewrites',cnt)
        if W==8:
            w=enc(W,[6]*4)
            for _ in range(cnt):
                w=one(micro(),w)[0]
            assert one(micro(),w)[0]=='RETRY'
if __name__=='__main__':verify()
