"""Replay the ternary machine, using just Python's standard library."""
from pathlib import Path
from itertools import product

BASE = Path(__file__).resolve().parent
CODE = "2LI2RL0LI_2RH2RJ2RH_1LA2RK1LI_1LF2LD2LD_2RB0LD0LC_1RG1RG1RH_0LG0RB2LL_1LA0RJ1LA_1LE1RZ1LC_2RG2RB1LI_1RH1RB1LD_0LK0RK2LL"
P,Q,B,R,K,S,T = "JBICKDL"


def marks(w, at=0):
    return {at+i: int(s) for i,s in enumerate(w) if s!="0"}


class Tape:
    def __init__(self,q="A",p=0,w=""):
        self.q,self.p,self.t = q,p,marks(w)
        self.n = 0
        self.visited = set()

    def step(self):
        s = self.t.get(self.p,0)
        self.visited.add((self.q, s))
        i = ord(self.q)-65
        a = CODE.split("_")[i][3*s:3*s+3]
        if a[0]=="0":
            self.t.pop(self.p,None)
        else:
            self.t[self.p]=int(a[0])
        self.q = a[2]
        self.p += 1 if a[1]=="R" else -1
        self.n += 1


def windows(verbose=False):
    cases=[]
    def test(q,w,p,v,out,j):
        t=Tape(q,p,w)
        assert len(w)==len(out)
        for k in range(1,31):
            assert t.q!="Z" and 0<=t.p<len(w), (q,w,p,t.q,t.p,t.t)
            t.step()
            if (t.q,t.p,t.t)==(v,j,marks(out)):
                cases.append((q,w,p,v,out,j,k))
                return
        raise AssertionError((q,w,p,v,out,j,t.t,t.q,t.p))

    for v,d in [("01","20"),("1","2")]:
        test(P,v,0,Q,d,len(v))
        test(Q,v,0,P,d,len(v))
        test(B,d,len(d)-1,R,v,-1)
        test(R,d,len(d)-1,B,v,-1)
    test(P,"2",0,B,"1",-1)
    for a in "02":
        test(P,"0"+a,0,T,"2"+a,-1)
        for b in "02":
            test(Q,b+a,0,B,"01",-1)
    test(B,"10",1,S,"01",-1)
    test(R,"10",1,K,"20",2)
    test(R,"1",0,K,"2",1)
    test(K,"01",0,P,"10",2)
    test(K,"1",0,Q,"1",1)
    test(S,"10",1,Q,"10",2)
    test(S,"20",1,P,"10",2)
    for a in "12":
        test(S,a,0,S,"2",-1)
    test(T,"20",1,S,"10",-1)
    test(T,"2",0,T,"2",-1)
    test(T,"102",1,"Z","101",1)
    if verbose:
        for q,w,p,v,o,j,k in cases:
            print(f"{q}({w},{p}) -> {v}({o},{j}) in {k}")
    return len(cases)


def bracket(a):
    d=0
    s=""
    for j in a:
        assert 0<=j<=d
        s+="C"*(d-j)+"O"
        d=j+1
    return s[:-1]


def pos(a):
    return 3*(len(a)-1)-a[-1]


def advance(a,h):
    assert h>pos(a)
    if not a[-1]:
        return a[:-1],h
    i=len(a)-2
    while a[i]>=a[-1]:
        i-=1
    block=a[i:-1]
    w=a[:-1]
    last=pos(a)-2
    for idx in range(2*h+10):
        d=block[idx%len(block)]
        start=3*len(w)-d
        stop=max(last+2,h+1)
        if start>stop:
            return w,stop
        last=start
        w.append(d)
    raise AssertionError("no closing token")


def matches(t,left,a,h):
    if t.q!=S or t.p!=left+pos(a)-1:
        return False
    if any(i<left-2 or i>left+h for i in t.t):
        return False
    def read(i):
        return t.t.get(i,0)
    if (read(left-2),read(left-1))!=(1,0):
        return False
    j=left
    for s in bracket(a):
        if s=="O":
            if (read(j),read(j+1))!=(2,0):
                return False
            j+=2
        else:
            if read(j) not in (1,2):
                return False
            j+=1
    assert j==left+pos(a)
    return ((read(j),read(j+1))==(1,0)
            and all(read(i)==2 for i in range(j+2,left+h+1)))


def one(t,left,a,h):
    assert matches(t,left,a,h)
    b,g=advance(a,h)
    for _ in range(200*(g+5)**2):
        t.step()
        if t.q=="Z":
            assert not b and a==[0] and len(t.t)==h+2, (t.n,t.t,a,h)
            return b,g
        if b and matches(t,left,b,g):
            return b,g
    raise AssertionError((a,h,b,g,t.q,t.p,t.t))


def small(maxlen=8):
    cases=0
    for n in range(maxlen+1):
        for s in product("OC",repeat=n):
            a=[];d=0
            for v in s:
                if v=="O":
                    a.append(d)
                    d+=1
                else:
                    d-=1
                    if d<0:
                        break
            if d<0:
                continue
            a.append(d)
            assert bracket(a)=="".join(s)
            for gap in (1,2,3,4,7):
                for cs in product("12",repeat=s.count("C")):
                    it=iter(cs)
                    data="".join("20" if z=="O" else next(it) for z in s)
                    t=Tape(S,len(data)+1,"10"+data+"10"+"2"*(gap-1))
                    one(t,2,a,len(data)+gap)
                    cases+=1
    return cases


def replay():
    t=Tape()
    for i in range(209):
        t.step()
    assert (t.n,t.q,t.p)==(209,"D",-1)
    left=-20
    a=list(range(11));h=23
    assert t.t==marks("10"+"20"*10+"1022",-22)
    print("boot",t.n,t.q,t.p,a,h)
    for i in range(40):
        a,h=one(t,left,a,h)
    print("after 40 rounds",t.n,len(a),h,"".join(map(str,a)))
    assert t.n==5492 and len(a)==50
    assert {q for q,_ in t.visited} == set("ABCDEFGHIJKL")
    assert {s for _,s in t.visited} == set(range(3))
    assert h==141 and "".join(map(str,a))=="01234567899878767876765678767656765654567876765678"
    for p in [16,15,14]:
        assert a[p]>0 and min(a[1:p])>0 and h>=3*p+12
        k=(h-3*p)//9
        h=3*p-63+(63*7**k+6**k-1)//6**k
        print("prefix",p,"k",k,"lower bound",h)
    assert h==1274168985783308422944670262 and h>=32*(10**24+2)*14
    assert a[:10]==list(range(10))


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    import sys
    assert CODE==(BASE/"tri12.txt").read_text().strip()
    count=windows("--verbose" in sys.argv)
    assert count==27
    print("windows",count)
    replay()
    count=small()
    assert count==4325
    print("small cases",count)
