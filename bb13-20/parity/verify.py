"""Bit-level replay and finite, context-independent rewrite checks for parity20.
No third-party libraries are used. Run with Python 3.9+ without -O.
"""
from pathlib import Path
from itertools import product

# Internally, A and B are the two alternating right-going phases.
CORE = "1RH0RI_1RJ0RK_1LL1LM_0RE1LN_0RO0RP_1LE0LL_0LM0LQ_1RR1RB_1LR1LO_0LQ1RA_1LS1RA_1RT1LF_1LC0LC_1LD0LD_0RH0RB_0RS0LL_0LF1LG_0LC0RK_0RD1RZ_0RA1RE"
SWAP = str.maketrans("AG", "GA")
ROWS = CORE.translate(SWAP).split("_")
ROWS[0], ROWS[6] = ROWS[6], ROWS[0]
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


def prove_local(verbose=False):
    # Before the specified output, no cell outside the window may be read.
    rows = []
    def rule(q, src, pos, dest, dst, out, cap=60):
        t = Tape(q, pos, src)
        assert len(src) == len(dst)
        for n in range(1, cap+1):
            assert t.q != "Z" and 0 <= t.p < 2*len(src), (q, src, t.snapshot())
            t.step()
            if t.snapshot() == (dest, out, marks(pairs(dst))):
                rows.append((q, src, pos, dest, dst, out, n))
                return
        raise AssertionError((q, src, t.snapshot(), dest, dst, out))
    for m, v in [("3", "1"), ("1", "3")]:
        rule(P, m, 0, Q, v, 2)
        rule(Q, m, 0, P, v, 2)
        rule(B, v, 1, B, m, -1)
        rule(R, v, 1, R, m, -1)
    rule(P, "2", 0, B, "1", -1)
    rule(Q, "2", 0, R, "3", -1)
    rule(P, "000", 0, B, "100", -1)
    rule(P, "02", 0, R, "13", -1)
    rule(Q, "0", 0, T, "2", -1)
    rule(B, "2", 1, S, "3", -1)
    rule(S, "3", 1, S, "2", -1)
    for v in ("1","2"):
        rule(S, v, 1, P, "2", 2)
    for m, v, q in [("3", "2", P), ("1", "0", Q)]:
        rule(B, "0"+m, 1, q, "3"+v, 4)
        rule(R, "2"+m, 1, q, "2"+v, 4)
    rule(T, "3", 1, T, "2", -1)
    rule(T, "1", 1, S, "0", -1)
    rule(T, "23222", 5, S, "31022", -1)
    rule(S, "03", 1, P, "01", 4)
    rule(S, "000", 3, "Z", "302", 5)
    rule(S, "003102", 3, "Z", "302222", 5)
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
    # Computes vertex positions 2*i-depth[i], independently of the bit simulator.
    assert h > len(bracket(a))
    d = a[-1]
    if d == 0:
        return a[:-1], h
    i = len(a)-2
    while a[i] >= d:
        i -= 1
    block = a[i:-1]
    work = a[:-1]
    for j in range(h+3):
        x = block[j % len(block)]
        p = len(work)*2-x
        if p > h:
            return work, p
        work.append(x)
    raise AssertionError("missing cutoff")


def matches(t, left, a, h):
    if t.q != S:
        return False
    w = bracket(a)
    right = left + 2*len(w)
    k = (right-t.p-1)
    if k not in (0, 4) or (k and not w.endswith("OC")):
        return False
    if not t.t or min(t.t) < left or max(t.t) >= left + 2*(h+1):
        return False
    if t.read(right) != 0:
        return False
    if any(t.read(p) != 2 for p in range(right+2, left+2*(h+1), 2)):
        return False
    if k and (t.read(right-4), t.read(right-2)) != (3,1):
        return False
    return all(t.read(left+2*i) in ((1,2) if z=="O" else (3,))
               for i,z in enumerate(w[:len(w)-k//2]))


def next_round(t, left, a, h):
    assert matches(t,left,a,h)
    b, g = advance(a,h)
    for _ in range(200*(h+3)**2):
        t.step()
        if t.q=="Z":
            assert a in ([0], [0,0]) and len(t.t) >= h+1, (a,h,t.snapshot())
            return [],g
        if b and matches(t,left,b,g):
            return b,g
    raise AssertionError((a,h,b,g,t.snapshot()))


def replay(n=100):
    t = Tape("A", machine=STANDARD)
    for _ in range(357):
        t.step()
    t.q = t.q.translate(SWAP)
    t.table = parse(CORE)
    left = -4
    a, h = list(range(10)), 10
    print("boot",t.steps,t.q,t.p,sorted(t.t))
    assert t.snapshot()==(S,13,marks(pairs("22222222202"),left))
    for i in range(n):
        a,h = next_round(t,left,a,h)
    print("round",n,"steps",t.steps,"width",h,"vertices",len(a))
    print("depths", "".join(map(str,a)))
    return t,a,h


def check_small(max_len=7):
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
            for fuel in (1,2,3,4,7):
                for op in ("1","2"):
                    word="".join(op if letter=="O" else "3" for letter in stream)
                    t=Tape(S,2*length-1,word+"0"+"2"*fuel)
                    next_round(t,0,a,length+fuel)
                    n+=1
    return n


def certify(a, h):
    assert (len(a),h)==(75,149)
    assert ''.join(map(str,a))=="012345678776543201234544320123443201234332012332012322012301222012212101212"
    for p in [63,58,54,48]:
        assert a[p]==0 and all(d>0 for d in a[p+1:p+4]) and p+4<=len(a)
        k=(h-2*p)//6
        assert h-2*p>=8
        power=min(k,100)
        h=2*p-30+(30*5**power+4**power-1)//4**power
        print("prefix",p,"lower bound",h)
    assert h==147272804025
    assert a[:9]==list(range(9))
    assert h >= max(2048,32*(10**7+2)*(48+4))
    assert a[48]==0
    trees = ["0"+u for u in ''.join(map(str,a[:48])).split('0')[1:]]
    assert trees==["0123456787765432","0123454432","01234432","01234332","012332"]
    for tree in trees:
        # Each node has at most one non-leaf child, and it comes first.
        levels=list(map(int,tree))
        m=max(levels)
        assert m>=2 and levels[:m+1]==list(range(m+1))
        assert levels[m:]==sorted(levels[m:],reverse=True)
    print("prefix trees",*trees)
    return h


if __name__=="__main__":
    import sys
    if not __debug__:
        raise RuntimeError("Run without -O to enable proof checks")
    print(STANDARD)
    if "--write" in sys.argv:
        (BASE/"parity20.txt").write_text(STANDARD+"\n",encoding="ascii")
    assert (BASE/"parity20.txt").read_text(encoding="ascii").strip()==STANDARD
    print("local checks",len(prove_local("--verbose" in sys.argv)))
    _,a,h=replay()
    certify(a,h)
    print("small cases",check_small())
