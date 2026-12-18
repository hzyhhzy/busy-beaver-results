"""Direct checks of the BB14_W16_R9 nine-stage argument in nine14.zh-CN.md."""
from pathlib import Path
from itertools import product

from columns import marks, parse, step
from delay14 import local

HERE = Path(__file__).resolve().parent
ORDER = "GHIJKBFELNDMCA"
TABLE = "1RB1RA_1RI1RC_0LD1LG_0RE1LD_0LK1RF_1LM0RA_1RA0LH_1LG1LH_1RL0LJ_1RK1LI_0LH0LE_1RN0LH_1LK0LK_0RF1RZ"
P = "10"
HEADER = P*3 + "00111"
BOOT = HEADER + "10" + P*2 + "111"


def X(p,b,z,left=0):
    return "H",left+2*p-1,marks(P*p+"1"*(b+1)+"0"+z,left)


def run(t, q, h, tape, count, bounds=None):
    visits=set()
    for _ in range(count):
        if bounds is not None:
            assert bounds[0] <= h <= bounds[1]
        visits.add(q)
        q,h=step(t,q,h,tape)
    return (q,h,tape),visits


def machine():
    raw=dict(line.split() for line in (HERE/"wiki.txt").read_text().splitlines())["14"]
    wiki=parse(raw)
    names=dict(zip("ABCDEFGHIJKLMNZ",ORDER+"Z"))
    t=parse(TABLE)
    assert names["N"]=="A" and names["H"]=="E" and names["G"]=="F"
    assert {(names[s],a):(b,d,names[w]) for (s,a),(b,d,w) in t.items()}==wiki
    start,seen=run(t,"N",0,set(),322)
    assert start==X(4,1,BOOT,-23)
    assert seen==set(ORDER)
    assert run(t,"E",0,set(),258,(-18,4))[0]==X(4,1,HEADER,-17)
    windows=[
        ("H","10",1,2,("H",-1,"01")),
        ("H","00",1,2,("A",1,"11")),
        ("H","1",0,1,("H",-1,"1")),
        ("A","1",0,1,("A",1,"1")),
        ("A","011",0,5,("H",-1,"101")),
        ("A","010",0,3,("D",1,"110")),
        ("D","1",0,1,("D",-1,"1")),
        ("D","011",0,3,("A",3,"010")),
        ("A","00",0,2,("I",2,"11")),
        ("I","11",1,2,("I",-1,"10")),
        ("I","01",1,4,("H",-1,"10")),
        ("I","01",0,3,("H",-1,"10")),
        ("I","001",0,3,("Z",3,"111")),
        ("I","0000",0,5,("K",1,"1111")),
        ("K","11",1,4,("K",-1,"01")),
        ("K","0",0,1,("H",-1,"0")),
        ("K","1",0,1,("E",-1,"0")),
        ("E","10",1,2,("E",-1,"00"))
    ]
    for w in windows:local(t,*w)
    count=0
    for p,n,z in product(range(4,13),range(2,17),("","1","0011101","101011")):
        for u,s,c,target in [
            (2*n+2,"1",2*n+7,X(p-1,1,P*(n+1)+z)),
            (2*n+3,"1",2*n+8,X(p-1,1,"0"+P*(n+1)+z)),
            (2*n+2,"01",2*n+5,X(p,2*n+2,z)),
            (2*n+2,"0000",4*n+15,X(p-1,0,"01"*(n+2)+"11"+z)),
            (2*n+3,"0000",4*n+2*p+272,X(4,1,HEADER+"0"*(2*p-2)+P*(n+1)+"111"+z,-18))
        ]:
            before=marks(P*p+"1"*u+s+z)
            got,_=run(t,"I",2*p+u,before,c)
            assert got==target,(p,n,u,s,z,got,target)
            count+=1
    print("14 states, boot 322, reset 258,",len(windows),"local windows,",count,"boundary cases")


def residues(d):
    # W2 iterates have a contracting 2-cycle. Use one extra bit before halving.
    a,b=2**d,3**d
    def f(v):
        return ((pow(3,v+3,4*a)-5)//2)%(2*a)
    x=2
    for i in range(2*d):x=f(x)
    y=f(x)
    assert f(y)==x and x%2==0 and y%2==1
    h=pow(a,-1,b)
    def crt(v,r):
        return v+a*((-r*pow(4,-1,b)-v)*h%b)
    k,m=crt(x//2,5),crt(y//2,7)
    assert (k%4096,m%4096)==(1913,203)
    assert (4*k+5)%b==(4*m+7)%b==0
    return k,m


def stages(d):
    k,m=residues(d)
    coef=k*k*m+k*k+3*k*m+4*k-3
    assert coef==(k+3)*(k*(m+1)-1)+2*k
    add={0:16+2*m,2:16+4*k+2*k*m}
    z,prec=20,6**d
    result=[]
    while prec>=6:
        result.append(z)
        q,r=divmod(z,6)
        if r==4:break
        prec//=6
        z=(q*coef+add[r])%prec
    assert [z%6 for z in result]==[2,0,0,0,0,0,2,0,4]
    print("residues modulo 6^%d down to 6^%d:"%(d,d-8),result)
    return result


if __name__=="__main__":
    if not __debug__:raise RuntimeError("Run with assertions")
    machine()
    low,high=stages(12),stages(16)
    assert low==[z%6**(12-i) for i,z in enumerate(high)]
    assert (3**122-5)//2>10**57
    print("halting residues",*[z%6 for z in low])
