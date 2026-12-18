"""Read the public BB(12) machine directly and check the eight-round argument."""
from itertools import product
from pathlib import Path
from columns import parse, step, marks
from delay14 import local
from nine14 import run, X, residues

HERE = Path(__file__).resolve().parent
P = "10"
REFERENCE = "1RB1RA_1RI1RC_0LD1LG_0RE1LD_1RZ1RF_0LL0RA_1RA0LH_1LG1LH_1RK0LJ_1RL1LI_0LL0RD_0LH1LK"


def machine():
    line = dict(l.split() for l in (HERE/"wiki.txt").read_text().splitlines())["12"]
    wiki, table = parse(line), parse(REFERENCE)
    name = dict(zip("ABCDEFGHIJKLZ", "GBCDEFAHIJKLZ"))
    assert {(name[s],a):(b,d,name[t]) for (s,a),(b,d,t) in wiki.items()} == table
    boot, seen = run(table, "G", 0, set(), 261)
    assert boot == X(4,1,P*3,-14)
    assert seen == set("ABCDEFGHIJKL")
    windows = [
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
        ("I","01010",0,9,("H",-1,"10010")),
        ("I","0100",0,4,("Z",4,"1001")),
        ("I","00",0,3,("K",-1,"10")),
        ("K","1110",1,8,("K",-1,"1010")),
        ("K","10",1,2,("K",-1,"10")),
        ("K","00",1,2,("H",-1,"00"))
    ]
    for w in windows:
        local(table,*w)
    # The 234-step link reads through the first two pairs, no cell farther right.
    link,_ = run(table,"I",4,marks("1111"+P*2),234,(-12,7))
    assert link == X(4,1,P*3+"00",-11)
    count = 0
    for p,k,t in product(range(6,14),range(1,16),("","0","111","010101","1001011")):
        for u,s,n,target in [
            (2*k+2,"1",2*k+7,X(p-1,1,P*(k+1)+t)),
            (2*k+3,"10",2*k+14,X(p-1,1,"0"+P*(k+1)+"0"+t)),
            (2*k+2,"01010",2*k+11,X(p,2*k+2,"010"+t)),
            (2*k+3,"01010",2*k+12,X(p,2*k+3,"010"+t))
        ]:
            got,_ = run(table,"I",2*p+u,marks(P*p+"1"*u+s+t),n)
            assert got == target,(p,k,s,t,got,target)
            count += 1
        u=2*k+2
        got,_=run(table,"I",2*p+u,marks(P*p+"1"*u+"00"+t),8*k+2*p+18+234)
        assert got == X(4,1,P*3+"00"+P*(p+k)+t,-15),(p,k,t,got)
        count += 1
    print("Reference BB(12), boot 261, link 234,",len(windows),"windows,",count,"handoffs")


def trace(bits):
    k,m = residues(bits)
    modulus = 2**bits
    a = (k*(m+1)-1) % modulus
    d = (7+k) % modulus
    assert a%2==1 and d%256==128
    rows = []
    for step in range(1,bits):
        rows.append((d%4096,(d & -d).bit_length()-1))
        if d%2:
            return rows
        modulus //= 2
        d=(7+k+a*(d//2))%modulus
    raise AssertionError("No odd remainder")


if __name__=="__main__":
    machine()
    seq = trace(24)
    assert seq == trace(40)
    assert seq == list(zip([1920,2240,2976,1392,616,60,1034,919],range(7,-1,-1)))
    print("Each row is (d mod 4096, v2(d))",seq)
