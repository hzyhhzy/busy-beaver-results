"""Check 17, 18 and 19 state binary records. Run with Python 3.9+, without -O."""
import sys
from itertools import product
from pathlib import Path
from fractions import Fraction

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent))
from intervals import towers, finite, w, norm, fs, budget_rank, rank, compare

TABLES = {
    17: ("G", 7465, -10, 75, 3, 1, "3"*13+"1", 57,
         "1RC0RC_1RD0RD_0LK1RA_1LF1RB_1RN1LF_1LE0LE_0LH1LH_1RO1LI_0RL1LG_1RZ0LI_1RD0LE_0LM0RA_1LJ0RB_0RL1RM_0RP1LJ_0LF0RQ_1RM0RE"),
    18: ("R", 48917, -24, 181, 5, 0, "54535353525154535353", 145,
         "0RC1RC_0RD1RD_0LK1RA_1LF1RB_1RN1LF_0LE1LE_0LO1LO_1RQ1LI_0RL1LG_1RZ0LI_0LE0RD_0LM0RA_1LJ0RB_0RL1RM_0LP1LP_0LH1LH_1RR1LJ_1LE0LA"),
    19: ("D", 8050, -17, 72, 5, 1, "55555555", 50,
         "1RC0RC_1RD0RD_0LK1RA_1LF1RB_1RN1LF_1LE0LE_0LO1LO_1LQ1LI_0RL1LG_1RZ0LI_1RD0LE_0LM0RA_1LJ0RB_0RL1RM_0LP1LP_0LH1LH_1RR1RJ_0RM0RS_0RC1RR"),
}


def parse(tab):
    d = {}
    alphabet="ABCDEFGHIJKLMNOPQRSTUVWXYZ"[:len(tab.split("_"))]
    for q, row in zip(alphabet, tab.split("_")):
        assert len(row) == 6
        for b in range(2):
            val, direction, dest = row[3*b:3*b+3]
            assert val in "01" and direction in "LR" and dest in alphabet+"Z"
            d[q,b] = int(val), 1 if direction=="R" else -1, dest
    assert sum(s=="Z" for _, _, s in d.values()) == 1
    return d


def normalize(raw, first):
    t=parse(raw)
    seen = [first]
    rows = []
    for q in seen:
        row = ""
        for x in range(2):
            b,d,s = t[q,x]
            if s != "Z" and s not in seen:
                seen.append(s)
            row += str(b) + ("R" if d>0 else "L") + ("Z" if s=="Z" else chr(65+seen.index(s)))
        rows.append(row)
    assert len(rows)*2 == len(t)
    return "_".join(rows),"".join(seen)


def pairs(bits, fuel=0):
    return "".join(x+"1" for x in bits)+"10"*fuel


def encode(a,d):
    return "".join(("1"*n).ljust(d,"0") for n in a).rstrip("0")


def marks(s,left=0):
    return {p for p,b in enumerate(s,left) if b=="1"}


def step(t,q,p,tape):
    b,dp,r = t[q,int(p in tape)]
    (tape.add if b else tape.discard)(p)
    return r,p+dp


def boot(size,write=False):
    initial,count,left,right,d,flip,digits,h,raw = TABLES[size]
    a = list(map(int,digits))
    bits = encode(a,d)
    new, order = normalize(raw,initial)
    assert len(order)==size
    path = HERE / ("column%d.txt"%size)
    if write:
        path.write_text(new+"\n",encoding="ascii")
    assert new == path.read_text(encoding="ascii").strip()
    q,p,r,x = initial,0,"A",0
    t,u = parse(raw),parse(new)
    tape,other,seen,slots=set(),set(),set(),set()
    for j in range(count):
        seen.add(q)
        slots.add((q,int(p in tape)))
        q,p=step(t,q,p,tape)
        r,x=step(u,r,x,other)
        assert q==order[ord(r)-65] and p==x
    assert tape==other==marks(pairs("0"*d+bits,h-len(bits)),left)
    assert q=="J" and p==right==left+2*(d+len(bits))-1
    print(size,"order",order,"at",count,r,x,"ones",len(tape),"length",len(bits),
          "states used",len(seen),"edges used",len(slots))
    return t,a,h,slots


def windows(d,flip):
    yield "J","01",1,"J","10",-1
    yield "J","11",1,"G","10",-1
    yield "J","0",0,"Z","1",1
    for v in product("01",repeat=d-1):
        tail = pairs(v)
        yield "G","11"+tail,2*d-1,"G","11"+tail,-1
        yield "G","01"+tail,2*d-1,"A","00"+tail,2
    for i,j in product("01",repeat=2):
        yield "E",i+"0"+j+"1",1,"AB"[int(j)],i+"1"+j+"0",4
    for b in "01":
        y=str(int(b)^flip)
        for p in "AB":
            yield p,b+"1",0,p,y+"1",2
        yield "E",y+"1",1,"E",b+"1",-1
    yield "A","10",0,"E","01",-1
    yield "B","10",0,"E","11",-1
    yield "A","00",0,"E","00",-1
    yield "B","00",0,"E","01",-1
    yield "E","0000",1,"J","0110",1


def local(t,d,flip,boot_slots):
    used=set()
    for q,s,p,r,u,x in windows(d,flip):
        tape=marks(s)
        for j in range(32):
            assert 0<=p<len(s) and q!="Z",(q,s,p,r,u,x)
            used.add((q,int(p in tape)))
            q,p=step(t,q,p,tape)
            if (q,p,tape)==(r,x,marks(u)):
                break
        else:
            raise AssertionError((q,s,p,r,u,x))
    assert used|boot_slots==set(t)
    print("local windows",len(list(windows(d,flip))),"boot only",sorted(set(t)-used))


def bits_next(bits,h,d):
    r=len(bits)-1
    assert bits[r]=="1" and r<h
    j=r-d
    while j>=0 and bits[j]=="1":
        j-=d
    v=("0"*d+bits)[j+d:r+d]
    return (bits[:r]+v*((h-r+len(v)-1)//len(v)))[:h].rstrip("0"),h+1+v.count("1")


def next_digits(a,h,d):
    k=a[-1]
    assert 1<=k<=d and h>=d*(len(a)-1)+k
    j=len(a)-1
    while j and a[j-1]>=k:
        j-=1
    b=a[j:-1]+[k-1]
    q,r=divmod(h,d)
    n=q+(r!=0)-j
    res=a[:j]+(b*((n+len(b)-1)//len(b)))[:n]
    if r:
        res[-1]=min(res[-1],r)
    while res and res[-1]==0:
        res.pop()
    return res,h+1+sum(b)


def replay(t,a,h,d,n=4096):
    bits=encode(a,d)
    tape=marks(pairs("0"*d+bits,h-len(bits)))
    q,p="J",2*(d+len(bits))-1
    clock=0
    for it in range(n):
        a,hh=next_digits(a,h,d)
        b,gh=bits_next(bits,h,d)
        assert b==encode(a,d) and gh==hh
        if it<8:
            dest=2*(d+len(b))-1
            target=marks(pairs("0"*d+b,hh-len(b)))
            send=False
            for _ in range(80*(h+2)**2):
                q,p=step(t,q,p,tape)
                clock+=1
                if q=="A":
                    send=True
                if send and q=="J" and p==dest:
                    assert tape==target
                    break
            else:
                raise AssertionError("failed replay")
        bits,h=b,hh
        if it in [7,n-1]:
            print(it+1,"rounds h",h,"bits",len(bits),"prefix","".join(map(str,a[:32])),
                  "time in first 8",clock)
    return a,h


def val(digits):
    powers=[]
    i=0
    while i<len(digits):
        if digits[i]==0:
            powers.append(())
            i+=1
            continue
        j=i
        while j<len(digits) and digits[j]:
            j+=1
        powers.append(val([c-1 for c in digits[i:j]]))
        i=j
    return tuple(sorted(powers,reverse=True))


def width(d,z):
    length=2*d
    return int(length*Fraction(length+1,length)**(z//(3*d)))


def verify(n,write=False):
    t,a,h,slots=boot(n,write)
    begin,t0,_,_,d,flip,_,_,_=TABLES[n]
    local(t,d,flip,slots)
    rho=val(a)
    assert t0+32*(h+d)+100<10**6
    v,g=replay(t,a,h,d,20 if n==19 else 4096)
    power=12000//(6*d)
    assert width(d,3*d*power)>(6*d*(power+1))**2
    assert Fraction(2*d+1,2*d)>Fraction(power+2,power+1)**2
    if n==17:
        assert g==4499 and v[:17]==[3]*13+[0,3,3,3]
        enough=width(d,g-d*14)
        assert enough > 10**33 > 64*(10**20+2)*(16+10)
        m=16
        a0=towers(2,finite(13))
        assert fs(towers(3),12)==a0
        assert rho==w(a0+finite(1))
        compare(a0+finite(2),fs(towers(3),13),13)
        assert rank([0,1,2]+[3]*13)==w(a0)
    elif n==18:
        assert g==4783 and v[:4]==[5,4,5,3]
        for k in [3,2]:
            v,g=next_digits(v[:3]+[k],g,d)
            assert v[:4]==[5,4,5,k-1]
        v,g=next_digits(v[:4],g,d)
        assert v[:7]==[5,4,5,0,5,4,5]
        enough=width(d,4783-4*d)
        m=8
        a0=towers(3,towers(1)*2)
        assert fs(fs(towers(5),1),1)==a0
        assert rank([0,1,2,3,4,5,4,5])==w(a0)
        e=towers(3,w(finite(2)))
        compare(budget_rank(rho),w(e),10**6)
        compare(e+finite(1),fs(towers(5),2),2)
    elif n==19:
        assert v[:8]==[5]*7+[4] and g==6438
        for k in [4,3,2,1]:
            v,g=next_digits(v[:7]+[k],g,d)
            assert v[:8]==[5]*7+[k-1]
        assert v[8:11]==[5,5,5]
        enough=width(d,6438-8*d)
        m=12
        a0=towers(4,finite(7))
        assert fs(towers(5),6)==a0
        assert rank([0,1,2,3,4]+[5]*7)==w(a0)
        first,h1=next_digits(a,h,d)
        assert first==[5]*7+[4,5,5] and h1==90
        leading=val(first)[0]
        compare(leading+finite(1),fs(towers(5),7),7)
    assert enough>=max(12000,64*(10**10+2)*(m+10))
    print("free-width lower bound",enough,"ordinal comparisons OK")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required.")
    for n in TABLES:
        verify(n,"--write" in sys.argv)
