"""A concrete finite-input program for the 15-state two-symbol UTM.
Neary and Woods, Four Small Universal Turing Machines (2009), Table 16.
https://dna.hamilton.ie/assets/dw/NearyWoods-FI09.pdf
The circular transducer, sparse layout and compilation below are specific
to the forest process here. The interpreter is the published one.
"""
from collections import Counter, deque
from pathlib import Path
from sys import argv
from ring import SYMBOLS, RULES, HALT, START, step

BASE = Path(__file__).resolve().parent
MACHINE = "0RB1RA_1RC1RA_0LG0LE_0LF1LE_1RA1LD_1LD1LD_0LH1LG_1LI1LG_0RA1LJ_1LK1RZ_0RL1RN_0RM1RL_0LB1RL_0LC0RO_0RN1RN"
P, S, R, Z = "01", "11", "10", "00"


def layout(order="ocOCt.#", state_order=None):
    assert set(order) == set(SYMBOLS)
    strides = {k: (6 if k in ".#" else 4) for k in order}
    x = 1
    letter = {}
    for k in order:
        letter[k] = x
        x += strides[k]
    incoming = Counter(q for _, q in RULES.values())
    fanout = Counter(q for q, b in RULES)
    states = sorted(fanout, key=lambda q: (-incoming[q] / fanout[q], -incoming[q], q))
    if state_order:
        states = state_order
    occupied = set()
    frontier = 1

    def fits(x, items, take=False):
        nonlocal frontier
        u = set()
        for b, n in items:
            j = x + letter[b]
            u.update(range(j,j+n))
        if u & occupied:
            return False
        if take:
            occupied.update(u)
            frontier = max(frontier, max(u)+1)
        return True

    assert fits(0, [(b,4) for b in order], True)
    offset = {}
    for q in states:
        items = [(b, 2 + 2*len(RULES[q,b][0])) for a,b in RULES if a == q]
        for x in range(2,frontier+2,2):
            if min(x + letter[b] for b, _ in items) < 1:
                continue
            if fits(x,items,True):
                offset[q] = x
                break
        else:
            raise ValueError(q)
    productions = {v: (v,0) for v in letter.values()}
    for (q,b), (w,s) in RULES.items():
        key = offset[q] + letter[b]
        assert key not in productions
        if s == HALT:
            productions[key] = (frontier,0)
        else:
            productions[key] = tuple(letter[c] for c in w) + (offset[s],)
    return letter,offset,productions,frontier


def body(seq):
    assert seq[0] > 0 and min(seq) >= 0
    return ((Z+P)*2).join(Z*i for i in reversed(seq))


def program(prod, halt):
    blocks = []
    k = 0
    for m, seq in sorted(prod.items()):
        assert m >= k + (2 if k else 1)
        blocks += [P*(m-k),body(seq)]
        k = m+2*(len(seq)-1)
    assert halt >= k+2
    return S + Z + P*(halt-k) + "".join(reversed(blocks))


def output(seq):
    return S.join(P*i for i in seq)


LETTER, OFFSET, PROD, STOP = layout()
HEADER = program(PROD,STOP)


def config(state,ring):
    return P*OFFSET[state] + "".join(P*LETTER[b]+S for b in ring)


def start(n):
    assert n >= 4
    data = config(START,"o"*(n+63)+".#")
    return HEADER+R+data, len(HEADER)+1


def write_files(also_program=True):
    (BASE/"u15.txt").write_text(MACHINE+"\n", encoding="ascii")
    if also_program:
        (BASE/"program.txt").write_text(HEADER+"\n", encoding="ascii")
        (BASE/"input4.txt").write_text(start(4)[0]+"\n", encoding="ascii")


def info():
    print("rules",len(PROD),"stop",STOP,"header bits",len(HEADER))
    print("letters",LETTER)
    print("states",OFFSET)
    for n in (4,10,1000):
        tape,h = start(n)
        print("n",n,"bits",len(tape),"minus 4n",len(tape)-4*n,"initial head",h)


def macro(q,queue):
    """One ring transition via one active production and the passive rotations."""
    k = len(queue)
    assert k >= 2
    pending = deque(LETTER[b] for b in queue)
    pending[0] += OFFSET[q]
    carry = 0
    w, r = RULES[q,queue[0]]
    for i in range(k + (len(w) if r != HALT else 0)):
        index = pending.popleft()
        seq = PROD[index]
        if i:
            assert seq == (index,0)
        pending.append(seq[0] + carry)
        pending.extend(seq[1:-1])
        carry = seq[-1]
    assert carry == 0
    if r == HALT:
        assert pending[0] == STOP
    else:
        nxt = deque(queue)
        assert step(q,nxt) == r
        expect = [LETTER[b] for b in nxt]
        expect[0] += OFFSET[r]
        assert list(pending) == expect
    return r


if __name__ == "__main__":
    info()
    if "--write" in argv:
        write_files()
