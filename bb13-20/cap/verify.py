"""Bit-level replay and finite, context-independent rewrite checks for cap19.
No third-party libraries are used. Run with Python 3.9+ without -O.
"""
from pathlib import Path
from itertools import product

# Internally, A and B are the two alternating right-going phases.
CORE = "1RH1RI_0RJ1RK_1LL0LL_1LG0LG_0RM0RI_1LE1LN_1RO1LD_1LD0LL_1RB1LP_1LH1LH_1RA0RA_1RQ1LC_0RP0RB_0LF0LF_0RR0RE_0RK1RM_1RE1LS_1RZ0LS_0LR1LF"
SWAP = str.maketrans("AL", "LA")
ROWS = [r[:2] + r[2].translate(SWAP) + r[3:5] + r[5].translate(SWAP)
        for r in CORE.split("_")]
ROWS[0], ROWS[11] = ROWS[11], ROWS[0]
STANDARD = "_".join(ROWS)
BASE = Path(__file__).parent
P, Q, B, R, K, S, T = "ABCDEFG"


def pairs(word):
    return "".join(format(int(c), "02b") for c in word)


def marks(bits, pos=0):
    return {pos+i for i, v in enumerate(bits) if v == "1"}


def parse(machine):
    return {(chr(65+i), k): (int(row[3*k]), 1 if row[3*k+1] == "R" else -1, row[3*k+2])
            for i, row in enumerate(machine.split("_")) for k in (0, 1)}


class Tape:
    def __init__(self, state, head=0, word="", machine=CORE):
        self.q, self.p, self.t = state, head, marks(pairs(word))
        self.table = parse(machine)
        self.steps = 0
        self.used = set()

    def step(self):
        key = self.q, int(self.p in self.t)
        self.used.add(key)
        w, d, self.q = self.table[key]
        (self.t.add if w else self.t.discard)(self.p)
        self.p += d
        self.steps += 1

    def read(self, i):
        return 2 * int(i in self.t) + int(i+1 in self.t)

    def snapshot(self):
        return self.q, self.p, self.t.copy()


def prove_local(verbose=False, machine=CORE):
    # Before the specified output, no cell outside the window may be read.
    rows = []
    def rule(q, src, pos, dest, dst, out, cap=60):
        t = Tape(q, pos, src, machine)
        assert len(src) == len(dst)
        for n in range(1, cap+1):
            assert t.q != "Z" and 0 <= t.p < 2*len(src), (q, src, t.snapshot())
            t.step()
            if t.snapshot() == (dest, out, marks(pairs(dst))):
                rows.append((q, src, pos, dest, dst, out, n))
                return
        raise AssertionError((q, src, t.snapshot(), dest, dst, out))
    for m, v in [("3","2"), ("2","3")]:
        rule(P, m, 0, Q, v, 2)
        rule(Q, m, 0, P, v, 2)
        rule(B, v, 1, B, m, -1)
        rule(R, v, 1, R, m, -1)
    rule(P, "1", 0, B, "2", -1)
    rule(P, "0", 0, T, "1", -1)
    rule(Q, "0", 0, R, "3", -1)
    rule(Q, "1", 0, R, "3", -1)
    rule(B, "0", 1, S, "3", -1)
    rule(S, "3", 1, S, "1", -1)
    rule(S, "1", 1, S, "1", -1)
    rule(S, "2", 1, P, "0", 2)
    rule(S, "0", 1, Q, "0", 2)
    rule(T, "3", 1, T, "1", -1)
    rule(T, "21", 1, S, "20", -1)
    for m, v, q in [("3", "0", P), ("2", "1", Q)]:
        rule(B, "1"+m, 1, q, "3"+v, 4)
        rule(R, "0"+m, 1, q, "2"+v, 4)
    rule(S, "0020", 3, "Z", "1001", 2)
    if verbose:
        for q, src, pos, dest, dst, out, n in rows:
            print(f"{q}({src},{pos}) -> {dest}({dst},{out}) in {n}")
    return rows


def bracket(a):
    word = ""
    d = 0
    for t in a:
        assert 0 <= t <= d
        word += "C"*(d-t)+"O"
        d = t+1
    assert word.endswith("O")
    return word[:-1]


def advance(a, h):
    # The complementary positions of opens at 2*i-depth[i] are closes.
    assert a and h > len(bracket(a))
    d = a[-1]
    if d == 0:
        return a[:-1], h
    i = len(a)-2
    while a[i] >= d:
        i -= 1
    block = a[i:-1]
    work = a[:-1]
    last = len(bracket(a))-1
    for j in range(2*h+6):
        x = block[j % len(block)]
        pos = 2*len(work)-x
        stop = max(last+1, h+1)
        if stop < pos:
            return work, stop
        work.append(x)
        last = pos
    raise AssertionError("missing closing parenthesis")


def matches(t, left, a, h):
    w = bracket(a)
    right = left + 2*len(w)
    if t.q != S or t.p != right-1:
        return False
    if not t.t or min(t.t) < left or max(t.t) >= left + 2*(h+1):
        return False
    if (t.read(right), t.read(right+2)) != (2,0):
        return False
    if any(t.read(p) != 1 for p in range(right+4, left+2*(h+1), 2)):
        return False
    return all(t.read(left+2*i) in ((2,) if z=="O" else (3,1))
               for i,z in enumerate(w))


def next_round(t, left, a, h):
    assert matches(t,left,a,h)
    b, g = advance(a,h)
    for _ in range(200*(h+3)**2):
        t.step()
        if t.q=="Z":
            assert a==[0] and len(t.t)==h+1, (a,h,t.snapshot())
            return [],g
        if b and t.q==S and t.p==left+2*(2*len(b)-2-b[-1])-1 and matches(t,left,b,g):
            return b,g
    raise AssertionError((a,h,b,g,t.snapshot()))


def replay(n=140):
    t = Tape("A", machine=STANDARD)
    for _ in range(800):
        t.step()
    t.q = t.q.translate(SWAP)
    t.table = parse(CORE)
    left = -13
    a, h = list(map(int,"0121122345")), 17
    print("boot",t.steps,t.q,t.p,sorted(t.t))
    assert t.snapshot()==(S,12,marks(pairs("222332322322220111"),left))
    for i in range(n):
        a,h = next_round(t,left,a,h)
    print("round",n,"steps",t.steps,"width",h,"vertices",len(a))
    print("depths", "".join(map(str,a)))
    return t,a,h


def check_small(max_len=8, machine=CORE):
    n=0
    for length in range(max_len+1):
        for stream in product("OC",repeat=length):
            a=[];d=0
            for letter in stream:
                if letter=="O":
                    a.append(d)
                    d+=1
                else:
                    d-=1
                    if d<0:
                        break
            if d<0:
                continue
            a.append(d)
            for gap in (1,2,3,4,7):
                for cl in ("3","1"):
                    word="".join("2" if letter=="O" else cl for letter in stream)
                    t=Tape(S,2*length-1,word+"20"+"1"*(gap-1),machine)
                    next_round(t,0,a,length+gap)
                    n+=1
    return n


def induced(levels, indices):
    # The selected vertices must be closed under taking parents.
    stack=[]
    for i,v in enumerate(levels):
        assert v<=len(stack)
        stack=stack[:v]
        if i in indices:
            assert all(j in indices for j in stack)
        stack.append(i)
    return "".join(str(levels[k]) for k in indices)


def certify(a,h):
    assert (len(a), h)==(65,135)
    assert ''.join(map(str,a))=="01211223444323201211223201211220121120121111111012110121012100000"
    for p in [56,52,47,37]:
        assert a[p]==0 and p+4<=len(a) and all(d>0 for d in a[p+1:p+4])
        k=(h-2*p)//6
        assert h-2*p>=8
        h=2*p-30+(30*5**k+4**k-1)//4**k
        print("prefix",p,"k",k,"lower bound",h)
    assert h==1107957434134333
    assert h>=max(2048,32*(10**11+2)*(37+4))
    trees = ["0"+u for u in ''.join(map(str,a[:37])).split('0')[1:]]
    assert trees==["012112234443232","012112232","0121122","012112"]
    projection=([0,4]+list(range(6,15)),[0,4,6,7,8],[0,4,5,6],[0,4,5])
    small=[induced(list(map(int,tree)), keep) for tree,keep in zip(trees,projection)]
    assert small==["01234443232","01232","0122","012"]
    assert induced(a,[0,4,6,7,8])=="01234"
    print("projected trees",*small)
    return h


if __name__=="__main__":
    import sys
    if not __debug__:
        raise RuntimeError("Run without -O to enable proof checks")
    print(STANDARD)
    if "--write" in sys.argv:
        (BASE/"cap19.txt").write_text(STANDARD+"\n",encoding="ascii")
    assert (BASE/"cap19.txt").read_text(encoding="ascii").strip()==STANDARD
    print("local checks",len(prove_local("--verbose" in sys.argv)))
    _,a,h=replay()
    certify(a,h)
    print("small cases",check_small())
