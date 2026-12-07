"""BB(20) time comparison. Standard Python 3.10+, no packages or network.
All checks are bounded. The proof of the whole computation is in runtime.zh-CN.md.
"""
from pathlib import Path
from collections import Counter
from itertools import product
if not __debug__:
    raise RuntimeError("Run without -O")
HERE=Path(__file__).resolve().parent
ORIGINAL="1RB0RB_1LC1RA_1LD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RA_1LP1LH_0LQ0LP_1RR0RS_0RN1RF_1RO1LM_0RD1RO_1RT1RN_1LT1RN_0LL0RB"
WIKI="0LR1RT_1LC1RR_0RD1RE_0RF1LG_0LH0LI_0RJ1RK_1LD0LD_1LL0LL_0LM1LE_1RZ0RN_1LO0RR_1LP1LH_0LQ0LP_1RS0RS_0RN1RF_1RO1LM_0RD1RO_1RB0RB_1LT1RN_0LL1RA"
NEW=(HERE/"root-20.bbchallenge.txt").read_text("ascii").strip()
DOMAIN=dict(M="0123",N="0123",L="0123",D="123",F="013",R="0123",T="02",E="123")
CASES=[(q,int(v)) for q,vs in DOMAIN.items() for v in vs]
def parse(raw):
    blocks=raw.split('_')
    assert len(blocks)==20 and raw.count('Z')==1
    t={}
    for k,block in enumerate(blocks):
        assert len(block)==6
        for j in (0,1):
            v,d,r=block[3*j:3*j+3]
            assert v in '01' and d in 'LR' and r in 'ABCDEFGHIJKLMNOPQRSTZ'
            t[chr(k+65),j]=int(v),1 if d=='R' else -1,r
    return t

class State:
    def __init__(self,t,q='A',x=0,s=()):
        self.q,self.x,self.s,self.t,self.n=q,x,set(s),t,0
    def step(self):
        b,d,u=self.t[self.q,int(self.x in self.s)]
        (self.s.add if b else self.s.discard)(self.x)
        self.x+=d
        self.q=u
        self.n+=1
    def config(self):
        return self.q,self.x,self.s
    def until(self,n):
        assert n<=2_000_000
        while self.n<n:self.step()
        return self
    def pair(self):
        left=self.x-int(self.q not in 'NFRT')
        v=2*(left in self.s)+(left+1 in self.s)
        tag=self.q,v
        assert tag in CASES
        start=self.n
        while self.q!='Z' and left<=self.x<=left+1:
            assert self.n-start<160
            self.step()
        return tag

def pair_results(t):
    answer={}
    for q,v in CASES:
        s={j for j in (0,1) if v&(2>>j)}
        r=State(t,q,int(q not in 'NFRT'),s)
        assert r.pair()==(q,v)
        answer[q,v]=r.config(),r.n
    return answer

def aligned_original():
    """Use the Wiki state names. Start this table in R at position -1."""
    swap=lambda q: {'A':'R','R':'A'}.get(q,q)
    return {(swap(q),b):(v,d,swap(r)) for (q,b),(v,d,r) in parse(ORIGINAL).items()}

def checkpairs():
    w,u=map(parse,(WIKI,NEW))
    orig=aligned_original()
    changes={q+str(b) for q,b in w if w[q,b]!=u[q,b]}
    assert changes=={'B0','C0','C1','O0','Q1'}
    a,b=pair_results(w),pair_results(u)
    old=pair_results(orig)
    assert all(old[k][0]==a[k][0] for k in a)
    assert {k:(old[k][1],a[k][1]) for k in a if old[k][1]!=a[k][1]} == {
        ('R',2):(3,5), ('N',0):(2,4), ('T',2):(3,7)
    }
    assert len(a)==len(b)==27
    assert all(a[x][0]==b[x][0] for x in a)
    cost={x:(a[x][1],b[x][1]) for x in a if a[x][1]!=b[x][1]}
    assert cost=={('M',1):(3,5)}
    print('27 pair actions agree. The only duration change is',cost)
    x,y=State(w).until(232),State(u).until(232)
    assert x.config()==y.config()==('M',2,{-10,-9,-6,-5,-3,-1,0,1,5,7})
    assert State(orig,'R',-1).until(209).config()==x.config()
    print('Identical full configuration at t=232')
    counts=Counter()
    # Stop at the first pair boundary at or after each reference time.
    for stop,expected in [(187_566,(187_566,200_014,6_224)),
                          (1_000_000,(1_000_001,1_078_427,39_213))]:
        while x.n<stop:
            k=x.pair()
            assert y.pair()==k
            counts[k]+=1
            assert x.q==y.q and x.x==y.x
        assert x.config()==y.config()
        m=counts['M',1]
        assert (x.n,y.n,m)==expected
        assert m>0 and y.n-x.n==2*m
        print("prefix",x.n,y.n,"extra",2*m,"M(01)",m)
    return w,u

def small(t,n):
    # Root with two leaves. D = OOC, initial width 4n.
    s={1,3,4,5}|set(range(8,8+2*(4*n-3),2))
    x=State(t,'M',5,s)
    while x.q!='Z':
        assert x.n<1_500_000
        x.step()
    assert len(x.s)==6*n+3
    return x.n
def count_checks(w,u):
    # These sample polynomials check timing conventions, not an extrapolation.
    for n in (4,6,10,16,20):
        a,b=small(w,n),small(u,n)
        assert a==39*n**3+75*n**2+146*n-29
        assert b==44*n**3+72*n**2+142*n-23
        print('two-leaf test',n,a,b)
    for m in range(1,100):
        assert sum(i*3*(m-i) for i in range(m))==(m**3-m)//2
        assert sum(3*i*(3*i+1)//2 for i in range(1,m+1))==3*m*(m+1)**2//2
    # Direct standalone deletion cost for a nonfinal root. The first O is 2.
    for p,i,q in product(range(4),range(5),range(1,8)):
        if p+i==0 and q<=2:continue
        d='113133'*p+'1133'*i+'13'*(q-1)
        d='2'+d[1:]
        s={2*j+k for j,b in enumerate(d+'022') for k in (0,1) if int(b)&(2>>k)}
        for table,rate in [(w,14),(u,16)]:
            state=State(table,'M',2*len(d)-1,s)
            for _ in range(1000):
                tag=state.pair()
                if tag==('E',1): break
            else: raise AssertionError("trim not reached")
            r=3*p+2*i+q-1
            assert state.n==rate*r+16*p+8*i+10+(2 if q>=2 else 4)-(rate-14)
    print('deletion costs, summation identities and sample tails verified')
if __name__=='__main__':
    count_checks(*checkpairs())
