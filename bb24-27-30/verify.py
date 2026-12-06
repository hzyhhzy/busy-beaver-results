"""Bounded checks. Python >= 3.10, no dependencies. Use python -B verify.py."""
from itertools import product
from pathlib import Path
from time import monotonic
from machine import advance, word, table, short24, phase

if not __debug__:
    raise RuntimeError("run without -O")

DIR = Path(__file__).resolve().parent
END = monotonic()+65
CAP = 60_000_000
TOTAL = 0
# independent of the generation of the numeric transition tables
S, B, R, K, A, F, T, P = range(1,9)
CODE = {"Z":0,"G":1,"O":2,"C":3,"X":2}


def load(d):
    n = 18+3*d
    raw = (DIR/f"lprss-{n}.tm").read_text("ascii").splitlines()
    assert len(raw) == n
    rows = []
    for idx,line in enumerate(raw):
        num,c0,c1 = line.split()
        assert int(num) == idx
        row = []
        for c in (c0,c1):
            assert c[0] in "01" and c[1] in "LR"
            dest = -1 if c.endswith("H") else int(c[2:])
            assert -1 <= dest < n
            row.append((int(c[0]), 1 if c[1]=="R" else -1, dest))
        rows.append(row)
    assert [tuple(s.split()[1:]) for s in raw] == table(d)
    assert sum(x[2]<0 for row in rows for x in row) == 1
    if n == 24:
        bc = (DIR/"lprss-24.bbchallenge.txt").read_text("ascii").strip()
        assert bc == short24()
        for row,pair in zip(rows,bc.split("_"),strict=True):
            assert len(pair)==6
            for j,(bit,step,dest) in enumerate(row):
                assert pair[3*j:3*j+3] == str(bit)+("R" if step>0 else "L")+("Z" if dest<0 else chr(65+dest))
    return rows


def bit(a,q,i):
    global TOTAL
    assert q>=0
    w,s,q=TR[q][i in a]
    if w:a.add(i)
    else:a.discard(i)
    TOTAL+=1
    if TOTAL & 65535 == 0:
        assert TOTAL<=CAP and monotonic()<END, "test budget"
    return q,i+s


def cells(letters):
    return {j for i,c in enumerate(letters) for j in (2*i,2*i+1) if CODE[c]>>(1-j%2)&1}


def local(d):
    # Each list is in physical order 00,01,10,11.
    p=phase(d)
    specs={
       S:[(0,A),(1,p),(1,p),(2,S)],
       B:[(3,K),(3,S),(3,B),(1,B)],
       R:[None,(1,K),(3,R),(1,R)],
       K:[None,(0,P),None,(1,A)],
       A:[(2,T),(3,A),(3,R),(2,A)],
       F:[(0,B),None,(3,R),None],
       T:[(2,-1),(0,S),(0,S),(2,T)],
       P:[(3,F),(3,P),(1,B),(2,P)],
    }
    for j in range(2,d+1):
        r=phase(j)
        specs[r]=[(3,F),(3,r),(3,phase(j-1)),(2,r)]
    left=(S,B,R,T)
    checks=0
    for q0,acts in specs.items():
        for c,act in enumerate(acts):
            if act is None:continue
            q,i=q0,int(q0 in left)
            a=cells("ZGOC"[c])
            for u in range(12):
                q,i=bit(a,q,i)
                if i not in (0,1) or q<0:break
            w,dst=act
            assert a==cells("ZGOC"[w]) and q==dst,(q0,c,act,q,a)
            if dst<0:assert (u,i)==(1,1)
            else:assert i==(-1 if dst in left else 2)
            checks+=1
    return checks


def seed():
    a=set()
    q=i=0
    for _ in range(110):
        q,i=bit(a,q,i)
    assert (q,i,a)==(S,0,{-11,-9,-7,-5,-3,-1,3,5})
    return {j+11 for j in a},i+11


def shape(a,i,v,h,d):
    w=word(v,d)
    assert i==2*len(w)-1 and h>len(w)
    assert a and min(a)>=0 and max(a)<=2*h+1
    for j,c in enumerate(w+"Z"+"X"*(h-len(w))):
        z=2*(2*j in a)+(2*j+1 in a)
        assert z==CODE[c] or c=="O" and z==1,(v,h,i,j,c,z)


def one(a,i,v,h,d):
    result,new_h=advance(v,h,d)
    q=S
    for k in range(2_000_000):
        if q==T and (i not in a or i-1 not in a):
            assert i%2==1
            break
        q,i=bit(a,q,i)
    else:
        raise AssertionError("bit round too long")
    for _ in range(2):
        q,i=bit(a,q,i)
    if result:
        assert q==S
        shape(a,i,result,new_h,d)
    else:
        assert q==-1 and a=={-2}|{2*j for j in range(h+1)} and len(a)==h+2
    return i,result,new_h


def small(d):
    batch=[[0]]
    cases=0
    for n in range(1,5):
        for v in batch:
            w=word(v,d)
            for patt in product("OG", repeat=n-1):
                it=iter(patt)
                z="".join(next(it) if c=="O" else c for c in w)
                for extra in (1,2,5):
                    one(cells(z+"Z"+"X"*extra),2*len(z)-1,v,len(z)+extra,d)
                    cases+=1
        batch=[v+[b] for v in batch for b in range(v[-1]+d+1)]
    return cases


def checkpoint(d):
    before=TOTAL
    a,i=seed()
    v,h=list(range(0,7*d,d)),8
    shape(a,i,v,h,d)
    # Compare bit-level tapes with an independent arithmetic step at every round.
    for j in range(400):
        assert len(v)<400 and h<1600
        i,v,h=one(a,i,v,h,d)
    assert (len(v),h)=={2:(112,384),3:(269,1057),4:(247,1209)}[d]
    assert v[:7]==[0,d,2*d,3*d,4*d,5*d,5*d-1]
    for x in (4,5):
        chain=[d*i for i in range(x+1)]
        assert v[:x+1]==chain and v[x+1]>=2
        grown,h2=advance(chain+[2],h,d)
        assert h2>h and grown[:4*len(chain)+1]==[v+j for j in range(4) for v in chain]+[4]
    # Direct comparison with five full LPrSS copies, section 8.
    chain=[d*i for i in range(6)]
    assert v[:6]==chain and v[6]>=d+1
    grown,h2=advance(chain+[d+1],h,d)
    assert h2>h and grown[:22]==[0]+4*chain[1:]+[d]
    assert 32*(25+4)*(11+4)<213675
    return len(v),h,TOTAL-before


def estimates():
    assert (384-5*24)//15 >= 17 and 11**17>5*10**17
    assert 165*(5-1)==660
    assert (660-5*18)//15>=38 and 11**19>6*10**19
    assert 165*(36-1)==5775
    assert (5775-5*12)//15>=76
    assert 165*(6**4-1)>32*13**2*(12+4)>8192
    # z >= h/2, k=floor(z/15), so h < 30(k+1).
    k=8192//30
    assert k==273
    assert 15*11**k > (30*(k+1))**3*10**k
    assert 11*(k+1)**3>10*(k+2)**3
    print("width inequalities and induction bases OK")


if __name__=="__main__":
    for d in (2,3,4):
        TR=load(d)
        n=local(d)
        m=small(d)
        k,h,steps=checkpoint(d)
        assert n=={2:31,3:35,4:39}[d] and m=={2:1485,3:3651,4:7293}[d]
        assert steps=={2:1418298,3:222082,4:382708}[d]
        print(f"d={d}, {len(TR)} states: {n} pair actions, {m} one-round tests, "
              f"110-step launch and 400 rounds in {steps} bit steps, 400 rounds -> {k} vertices, width {h}")
    estimates()
    print(f"All checks passed. {TOTAL} individual transitions replayed.")
