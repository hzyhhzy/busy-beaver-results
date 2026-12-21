"""Variant near Goucher/Astra. State X is the initial state in the named table.
No external packages. Run with Python 3.10+ and assertions enabled.
"""
from functools import cache

NAMED = ("1RV0RV_1LB1LD_0RO1LI_1LD0LN_1RX1RE_1RA1RP_0RG0RQ_0RH1RQ_"
         "0LW0RS_1LM1LJ_1LF1RK_0LD1LQ_1LT1LT_0LJ1LN_0R-0RE_1LL0RP_"
         "0RC1LU_1RG1RH_0RK1RS_0RI0RM_0LU0LR_1LK0LF_0LB0RC_1RD1RQ")
LABELS = 'ABCDEFGHIJKLMNOPQRSTUVWX'
T = {(s,b): (int(row[i]), 1 if row[i+1]=='R' else -1, row[i+2])
     for s,row in zip(LABELS,NAMED.split('_')) for i,b in [(0,0),(3,1)]}

def canonical():
    # Use the permutation swapping A and X in the exported table.
    tr = str.maketrans('AX','XA')
    rows = NAMED.split('_')
    rows[0],rows[-1] = rows[-1],rows[0]
    return '_'.join(rows).translate(tr)

def run(q='X', bits=(), limit=300000):
    h=0
    w=set(bits)
    for j in range(limit+1):
        yield j,q,h,w
        if q=='-': return
        b,d,q=T[q,int(h in w)]
        if b:w.add(h)
        else:w.discard(h)
        h+=d
    raise AssertionError("test step limit")

def roots():
    found=[]
    for n,s,h,w in run():
        if s!='F' or h in w or any(k not in w for k in (h+1,h+2,h+3)):continue
        a=0
        while h-1-a in w:a+=1
        if h-a-2 in w:continue
        b=0
        while h+1+b in w:b+=1
        if b!=a+1 or {j for j in w if j>h+b}!=set(range(h+b+2,h+b+2+a)):continue
        found.append((n,a,b+1))
        if len(found)==3:break
    assert found==[(339,6,8),(2896,18,20),(261639,42,44)],found
    return found

@cache
def value(p,t):
    if p==0:return t
    if t & (t-1)==0:return 0
    return value(value(p,t+1),p-1)

def finite_products(order):
    # Independent construction of the ordinary Laver table, using
    # representatives 1,...,W (W is zero) and the successor recurrence.
    W=2**order
    table=[None]*W+[list(range(W+1))]
    for a in range(W-1,0,-1):
        row=[W,a+1]
        while len(row)<=W:
            assert row[-1]>a
            row.append(table[row[-1]][a+1])
        assert row[W]==W
        table[a]=row
    for p in range(1,W):
        for t in range(1,W+1):
            b=(1<<(t-1).bit_length())-t
            assert value(p,t)==W-table[W-p][b]
    if W>=16:
        k=W//4
        assert (value(3*k-6,3*k-4)==0)==(table[6][4]% (2*k)==0)
    return W*(W-1)

def check(p,t,dirt):
    cut=p+t
    sentinel=set(range(cut+1,cut+4)) | {cut+5}
    bits=set(range(p-1))|set(range(p,p+t))|sentinel|set(dirt)
    z=value(p,t)
    for n,q,h,w in run('E',bits,2000000):
        if q!='E' or h-1 in w or h-2 in w:continue
        if h==cut+2:
            assert z==0 and {x for x in w if x>=h-2}==sentinel-{cut+1}
            return n
        if h<=cut and cut not in w and all(x in w for x in range(h,cut)):
            assert z==cut-h+1 and {x for x in w if x>=cut}==sentinel
            return n
    raise AssertionError((p,t))

def diagonal_counts():
    for ell in range(4,15):
        k=2**ell
        exponent=0
        for r in range(2,k-5):
            R=1<<((r+1).bit_length()-1)
            assert (2*k-2*R)+2<=2*k-r-2*(r==k-6)
            exponent+=ell-(R.bit_length()-1)
        assert exponent==2*k-3*ell-5
        assert sum(8*k*k+4*k*(t-1) for t in range(2*k+1,4*k))==(
            2*k-1)*(20*k*k-4*k)>32*k**3

def live_halt():
    for j,s,h,w in run('E',set(range(5)) | set(range(6,9))):
        if s=='-':return j
    raise AssertionError()

if __name__=='__main__':
    diagonal_counts()
    print('A start',canonical())
    print('blank roots',roots())
    print('finite products',sum(finite_products(n) for n in range(1,9)))
    cases = [check(p,t,dirt) for p in range(1,12) for t in range(1,9)
             for dirt in ((),range(-25,-2))]
    print('arithmetic samples',len(cases),'steps',sum(cases))
    print('halt on finite nonblank test',live_halt())
