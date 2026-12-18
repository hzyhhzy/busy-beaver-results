"""Exact finite checks for Stack13 and its comparison machine.
Run with Python 3.9+ starting in bb13-20. No heuristic emulator.
"""
from pathlib import Path
from itertools import product

HERE = Path(__file__).resolve().parent
TABLE="1RB1RA_1RI1RC_0LD1LG_0RE1LD_1LK1RF_0RI0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LM1LK_0LG1LL"
ORDER="FIEKLMGABJHCD"
ORIGINAL="1RB1RA_1RI1RC_0LD1LG_0RE1LD_0LM1RF_1RG0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LM1LK_0LG1LL"
PAIRS=lambda k:"10"*k
BINARY="ABCDEFGHIJKLM"


def parse(m):
    d={}
    assert len(m.split("_"))==13
    for q,line in zip(BINARY,m.split("_")):
        assert len(line)==6
        for b in (0,1):
            w,v,r=line[3*b:3*b+3]
            assert w in "01" and v in "LR" and r in BINARY+"Z"
            d[q,b]=(int(w),1 if v=="R" else -1,r)
    return d


def marks(s,x=0):
    return {x+k for k,c in enumerate(s) if c=="1"}


def step(m,t,q,x):
    b,d,r=m[q,int(x in t)]
    if b:t.add(x)
    else:t.discard(x)
    return r,x+d


def X(p,b,z):
    return ("H",2*p-1,marks(PAIRS(p)+"1"*(b+1)+"0"+z))


def Y(p,u,z):
    return ("I",2*p+u,marks(PAIRS(p)+"1"*u+z))


def translate(c,x):
    q,h,t=c
    return q,h+x,{y+x for y in t}


def segment(m,c,end,n=750,exact=None,bounds=None):
    q,h,t=c
    for j in range(1,n+1):
        if bounds:assert bounds[0]<=h<bounds[1]
        q,h=step(m,t,q,h)
        if (q,h,t)==end:
            assert exact is None or j==exact
            return j
    raise AssertionError((q,h,t,end))


def boot(m,new):
    state,n,shift,tail=("F",377,-20,"010001010101") if new else ("A",402,-21,"0100100101011")
    t=set()
    q,x=state,0
    visited=""
    for _ in range(n):
        if q not in visited:visited+=q
        q,x=step(m,t,q,x)
    assert (q,x,t)==translate(X(6,3,tail),shift)
    if new:assert visited==ORDER
    return n


def checks(m,new):
    windows=[
        ("A","1",0,1,"A","1",1),("D","1",0,1,"D","1",-1),
        ("H","1",0,1,"H","1",-1),("H","10",1,2,"H","01",-1),
        ("H","00",1,2,"A","11",1),("D","011",0,3,"A","010",3),
        ("A","010",0,3,"D","110",1),("A","011",0,5,"H","101",-1),
        ("A","00",0,2,"I","11",2),("I","11",1,2,"I","10",-1),
        ("I","01",1,2,"H","10",-1),("I","0101",0,7,"H","1110",-1),
        ("I","00",0,3,"L","01" if new else "10",-1),
        ("L","11",1,2,"L","01",-1),("L","10",1,2,"L","10",-1),
        ("L","000",2,5,"I","111",3),("L","01",1,2,"Z","11",1),
        ("I","0100101",0,13,"H","1011110",-1) if new else
        ("I","0100",0,4,"A","1111",4)]
    for q,s,h,n,r,w,g in windows:
        assert len(s)==len(w)
        segment(m,(q,h,marks(s)),(r,g,marks(w)),n,n,(0,len(s)))
    # A fixed bridge. No guard is read to the right of the fifth pair.
    segment(m,Y(0,3,PAIRS(5)),translate(X(6,3,"0100"),-8),182,182,(-9,13))
    num=0
    for p,k,t in product((6,7,9,14),range(2,12),("","0","111","10100101","01101010")):
        u=2*k+2
        segment(m,Y(p,u,"1"+t),X(p-1,1,PAIRS(k+1)+t))
        segment(m,Y(p,u+1,"10"+t),X(p-1,3,"0"+PAIRS(k)+"0"+t))
        for parity in (0,1):
            segment(m,Y(p,u+parity,"01010"+t),X(p,u+parity+2,"0"+t))
        s=(PAIRS(k+1)+"1") if new else (PAIRS(k)+"110")
        segment(m,Y(p,u,"00"+t),translate(X(6,3,"0100"+PAIRS(p-5)+"0"+s+t),-11))
        q,h,a=Y(p,u+1,"00"+t)
        for _ in range(3+u+2):
            if q=="Z":break
            assert h>=2*p-1
            q,h=step(m,a,q,h)
        assert q=="Z" and h==2*p and all(i in a for i in range(0,2*p,2))
        num+=6
        if new:
            for b in (2,3,8):
                segment(m,Y(p,u,"0100"+PAIRS(b)+"1"+t),X(p,u,"111100"+PAIRS(b-2)+"1"+t))
                num+=1
        else:
            for b in (2,3,8):
                segment(m,Y(p,u,"0100"+PAIRS(b)+"110"+t),X(p+b-1,u+5,"10"+t),1400)
                num+=1
    return len(windows),num


def walk(new,precision=30):
    """One factor of 3 lost per stock. Store d rather than the full physical tape."""
    mod=3**precision
    k=-5*pow(4,-1,mod)%mod
    m=-7*pow(4,-1,mod)%mod
    assert (4*k+5)%mod==0 and (4*m+7)%mod==0
    d=(k+(1 if new else 3))%mod
    depth=0
    trace=[]
    for i in range(1,precision):
        q,r=divmod(d,3)
        trace.append((d,r,depth,mod))
        mod//=3
        p=(6+k+q*(k*m-1))%mod
        if not r:
            depth+=1
        elif new:
            # Top marker is consumed by Y, leaving a plain tail for C.
            if depth>0 and depth%2==0:
                return trace
            extra=4 if i==1 else (depth*(k+1)+1 if depth else 0)
            p+=k*k+(r==1)+extra
            depth=0
        else:
            if depth%2:
                return trace
            p+=(k if r==1 else k*(k-1)+1)+depth*(k+1)
            depth=0
        d=(p-5)%mod
    raise AssertionError("not enough precision")


def verify():
    ref=dict(line.split() for line in (HERE/"wiki.txt").read_text().splitlines())
    assert ref["13"]==ORIGINAL
    old,m=parse(ORIGINAL),parse(TABLE)
    assert {s for s in old if old[s]!=m[s]}=={("E",0),("F",0)}
    t=parse((HERE/"stack13.txt").read_text().strip())
    order=dict(zip(BINARY+"Z",ORDER+"Z"))
    for (q,b),(w,d,s) in t.items():
        assert m[order[q],b]==(w,d,order[s])
    assert sum(v[2]=="Z" for v in t.values())==1
    for new,tab in ((False,old),(True,m)):
        n=boot(tab,new)
        v,h=checks(tab,new)
        a=walk(new)
        b=walk(new,40)
        assert max(depth for _,_,depth,_ in a) == (2 if new else 4)
        assert len(a)==len(b)==(21 if new else 19)
        assert all((x%z,r,l)==(y%z,s,j) for (x,r,l,z),(y,s,j,_) in zip(a,b))
        print("Stack13" if new else "M13_19","boot",n,"windows",v,"handoffs",h)
        print("rounds",len(a),"d mod 3","".join(str(r) for _,r,_,_ in a))
        print("extra entries","".join(str(j) for _,_,j,_ in a))
        print("d mod 729",*(d%729 for d,_,_,_ in a))
        if not new:
            # Different convention. The public table counts our residual d plus one.
            public=(7845264905,3323341382,1024923929,236202590,125781898,36336568,
                    6311965,107002,939162,371754,147156,21347,4758,3527,438,
                    359,156,55,12)
            assert [(x+1)%3**(21-i) for i,(x,_,_,_) in enumerate(a)]==list(public)
    assert (3**122-5)//2>10**57
    print("Two tables and both residue trajectories OK")


if __name__=="__main__":
    verify()
