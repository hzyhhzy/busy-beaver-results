"""Packed 15-state family. The fixed interpreter comes from Neary & Woods,
Four Small Universal Turing Machines, Table 16. The reverse sweep, adder
tokens, and compiled finite-input family are local to this construction.
"""
from collections import deque
from pathlib import Path
from sys import argv
import reverse as ring
from compile15 import P, S, R, Z, BASE, MACHINE, program, output

ORDER = ("scan", "clean", "seek", "sendO", "sendC", "shiftO", "shiftC",
         "payC", "trim", "halt")
LETTER = dict(zip(ring.SYMBOLS, (1, 11, 25, 33, 39, 19)))
VALUE = {5:44, 9:114, 7:166}
COINS = dict(zip(ORDER, [(5,), (5,7), (7,7), (5,5), (9,5), (7,9), (9,), (9,9), (7,), (7,7)]))
OFFSET = {q:sum(VALUE[t] for t in v) for q,v in COINS.items()}
STOP = OFFSET[ring.HALT] + LETTER["."]


def layout():
    prod = {v:(v,0) for v in LETTER.values()}
    for t,v in VALUE.items():
        assert t not in prod
        prod[t] = (v,)
    for (q,b),(w,r) in ring.RULES.items():
        key = OFFSET[q]+LETTER[b]
        assert key not in prod
        if r == ring.HALT:
            assert (q,b) == ("trim","#")
            w = ""
        prod[key] = tuple(LETTER[s] for s in w) + COINS[r] + (0,)
    return prod


PROD = layout()
HEADER = program(PROD,STOP)


def config(q,w):
    return P*OFFSET[q]+"".join(P*LETTER[b]+S for b in w)


def start(n):
    assert n>=4
    return HEADER+R+config(ring.START,"C"+"o"*(n+63)+"#"),len(HEADER)+1


def info():
    print("rules",len(PROD),"stop",STOP,"header bits",len(HEADER))
    print("letters",LETTER,"offsets",OFFSET)
    for n in (4,10,1000):
        tape,h = start(n)
        print("n",n,"bits",len(tape),"minus 4n",len(tape)-4*n,"initial head",h)


def write_files():
    for name,z in (("u15.txt",MACHINE),("short.txt",HEADER),("short4.txt",start(4)[0])):
        (BASE/name).write_text(z+"\n",encoding="ascii")


def macro(q,word):
    """Rotate the queue without shortcuts. Empty end fields are left open."""
    assert len(word)>=2
    buf = deque(LETTER[x] for x in word)
    buf[0] += OFFSET[q]
    tail = 0
    def apply():
        nonlocal tail
        assert len(buf)>=2 or len(buf)==1 and tail>0
        seq = list(PROD[buf.popleft()])
        seq[0] += tail
        tail = seq.pop()
        buf.extend(seq)
    w,r = ring.RULES[q,word[0]]
    done = r==ring.HALT
    if done:
        assert word[1]=="."
        w = ""
    m = len(word)-1 + len(w)
    apply()
    for _ in range(m):
        assert buf[0] in LETTER.values()
        apply()
    for coin in COINS[r]:
        assert buf[0] == coin
        apply()
    assert tail==OFFSET[r]
    for _ in range(m):
        assert buf[0] in LETTER.values()
        apply()
    assert tail==0
    if done:
        assert buf[0]==STOP
    else:
        exp = deque(word)
        assert ring.step(q,exp)==r
        target = [LETTER[b] for b in exp]
        target[0] += OFFSET[r]
        assert list(buf)==target
    return r


def export_rules(path):
    with open(path,"w",encoding="ascii") as f:
        for (q,c),(w,r) in ring.RULES.items():
            if r==ring.HALT:
                w=""
            print(ORDER.index(q),ring.SYMBOLS.index(c),ORDER.index(r),len(w),
                  *(ring.SYMBOLS.index(k) for k in w),file=f)


if __name__=="__main__":
    info()
    if "--write" in argv:
        write_files()
    if "--export" in argv:
        export_rules(argv[argv.index("--export")+1])
