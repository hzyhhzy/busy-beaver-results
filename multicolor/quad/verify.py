"""A direct check of the 7-state, 4-symbol machine. Run without -O."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0, str(Path(__file__).resolve().parents[2] / "bb13-20"))
from cap.verify import bracket, advance

CODE = "2RE2RA1LA2LA_1LA2RD3RD1LA_1LF3RE1LC2LC_3LG2RB3RB2LC_1LB0RD1RB0LG_0RB3LF0RD3LF_1RZ2LF1RE3LG"
BASE = Path(__file__).resolve().parent
F180 = ("01234556789A98987898787678987876787676567898787678767656787676567656543432343232"
        "123432321232121012343232123212101232121012012011111011111010101")


def config(word, origin=0):
    return {origin+i:int(v) for i,v in enumerate(word) if v!='0'}


class Quad:
    def __init__(self, q="A", p=0, word=""):
        self.p,self.q = p,q
        self.t = config(word)
        self.n = 0
        self.visited = set()

    def step(self):
        idx = ord(self.q)-65
        s = self.t.get(self.p,0)
        move = CODE.split("_")[idx][3*s:3*s+3]
        self.visited.add(self.q+str(s))
        if move[0]=="0":
            self.t.pop(self.p,None)
        else:
            self.t[self.p] = int(move[0])
        self.p += 1 if move[1]=="R" else -1
        self.q = move[2]
        self.n += 1


def matches(t,left,a,h):
    w = bracket(a)
    if t.q!="F" or t.p!=left+len(w)-1:
        return False
    if t.t.get(left-1,0) or any(i<left or i>left+h for i in t.t):
        return False
    for i,b in enumerate(w):
        if t.t.get(left+i,0) not in ((2,) if b=="O" else (1,3)):
            return False
    return all(t.t.get(left+len(w)+i,0)==int(v)
               for i,v in enumerate("20"+"3"*(h-len(w)-1)))


def one(t,left,a,h):
    assert matches(t,left,a,h), (t.n,t.q,t.p,a,h)
    b,g = advance(a,h)
    for _ in range(100*(h+5)**2):
        t.step()
        if t.q=="Z":
            assert a==[0] and not b and len(t.t)==h+2
            assert t.t == {**{left+i:3 for i in range(h+1)},left-1:1}
            return b,g
        if b and t.q=="F" and t.p==left+2*len(b)-b[-1]-3 and matches(t,left,b,g):
            return b,g
    raise AssertionError((t.n,a,h,t.q,t.p,t.t))


def check_small(length=8):
    checks = 0
    for k in range(length+1):
        for w in product("OC",repeat=k):
            a,d = [],0
            for s in w:
                if s=="O":
                    a.append(d)
                    d+=1
                else:
                    d-=1
                    if d<0:
                        break
            if d<0:
                continue
            a.append(d)
            assert bracket(a)=="".join(w)
            for gap in [1,2,3,4,7]:
                for alt in product("13",repeat=w.count("C")):
                    choices = iter(alt)
                    pre = "".join("2" if s=="O" else next(choices) for s in w)
                    t = Quad("F",k-1,pre+"20"+"3"*(gap-1))
                    one(t,0,a,k+gap)
                    checks+=1
    return checks


def run(verbose=False):
    assert CODE==(BASE/'quad7.txt').read_text().strip()
    t = Quad()
    for _ in range(128):
        t.step()
    left=-2
    assert t.n==128 and (t.q,t.p)==("F",10)
    assert t.t==config("222222122222220",left)
    a,h=[*range(6),*range(5,12)],14
    print("boot",t.n,t.q,t.p,left,h,a)
    for i in range(180):
        a,h=one(t,left,a,h)
        if verbose and (i<8 or i%20==19):
            print("after",i+1,"steps",t.n,"width",h,"vertices",len(a))
    assert (t.n,h,len(a))==(131734,284,143)
    assert {s[0] for s in t.visited} == set("ABCDEFG")
    assert {s[1] for s in t.visited} == set("0123")
    code="".join("0123456789A"[j] for j in a)
    print("after 180 rounds",t.n,h,len(a),code)
    assert code==F180
    for p in [131,125,111,95]:
        assert not a[p] and min(a[p+1:p+4])>0 and h>=2*p+8
        k=(h-2*p)//6
        h=2*p-30+(30*5**k+4**k-1)//4**k
        print("prefix",p,"k",k,"lower bound",h)
    assert h==26188153084873296695603833886 and h>=32*(10**24+2)*99
    assert min(a[1:95])>=1
    assert a[:12]==list(range(6))+list(range(5,11))
    selected=[0,1,2,3,4,6,7,8,9,10,11]
    assert [a[i] for i in selected]==list(range(11))
    count=check_small()
    assert count==4325
    print("small cases",count)
    print("OK")


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to run these checks.")
    run("--verbose" in sys.argv)
