"""Finite checks for relay-21. Run with Python >=3.10 and assertions enabled."""
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O")

# Physical codes for the unprocessed part. Throughout a scan these SAME
# 2-bit words have a different interpretation on the processed side.
CODE = {"O": "01", "C": "11", "X": "10", "Z": "00"}
ENTER = dict(S=4, P=5, B=1, R=17, K=6, A=15, F=12, T=18, J=14)
# Pair actions on physical words 00,01,10,11 in that order.
MACRO = {
    "S": "L 0RA 2RP 2RP 2LS",
    "P": "R 3RF 3RP 1LB 1RP",
    "B": "L 3RK 3LB 3LS 1LB",
    "R": "L 0RK 3LR 2RK 1LR",
    "K": "R - 0RP 3RJ 2RA",
    "A": "R 2LT 3RA 3LR 1RA",
    "F": "R 0LB - 3LR -",
    "T": "L 2LB 0LS 0LB 2LT",
    "J": "R - - - -",
}
def load():
    rows = []
    for line in Path(__file__).with_name("relay-21.tm").read_text("ascii").splitlines():
        q, *cmds = line.split()
        assert int(q) == len(rows) and len(cmds) == 2
        row = []
        for cmd in cmds:
            assert cmd[0] in "01" and cmd[1] in "LR"
            dst = -1 if cmd[2:] == "H" else int(cmd[2:])
            assert -1 <= dst < 21
            row.append((int(cmd[0]), 1 if cmd[1] == "R" else -1, dst))
        rows.append(row)
    assert len(rows) == 21
    return rows

TABLE = load()

def bbchallenge():
    raw = Path(__file__).with_name("relay-21.bbchallenge.txt").read_text("ascii").strip()
    blocks = raw.split("_")
    assert len(blocks) == 21
    for pair, row in zip(blocks, TABLE, strict=True):
        assert len(pair) == 6
        for j, (write, delta, dst) in enumerate(row):
            symbol, direction, state = pair[3*j:3*j+3]
            assert symbol == str(write) and direction == ("R" if delta == 1 else "L")
            assert state == ("Z" if dst == -1 else chr(65+dst))
    print("42 BBChallenge transitions OK")

def bit(ones, q, i):
    assert 0 <= q < 21
    write, step, dest = TABLE[q][int(i in ones)]
    (ones.add if write else ones.discard)(i)
    return dest, i + step

def tape(word, offset=0):
    return {offset+i for i, b in enumerate("".join(CODE[c] for c in word)) if b == "1"}

def local():
    cases = 0
    for name, line in MACRO.items():
        direction, *actions = line.split()
        for c, act in zip("ZOXC", actions, strict=True):
            if act == "-":
                continue
            ones = tape(c)
            q, i = ENTER[name], int(direction == "L")
            for _ in range(12):
                q, i = bit(ones, q, i)
                if i not in (0, 1):
                    break
            w, d, target = act
            assert MACRO[target][0] == d
            assert (ones, q, i) == (tape("ZOXC"[int(w)]), ENTER[target], 2 if d == "R" else -1), (name, c)
            cases += 1
    assert cases == 29
    # Compare the b=1 shortcut with normal completion followed by a full match.
    for name,word,h,num in [("T","XCXXX",5,6),("S","XCZXX",3,10)]:
        ones,q,i=tape(word),ENTER[name],h
        for _ in range(num):
            q,i=bit(ones,q,i)
        assert (ones,q,i)==(tape("COZXX"),ENTER["S"],-1)
    print("29 pair actions and fused matching OK")

def seed():
    q,i,ones=0,0,set()
    for _ in range(187):
        q,i=bit(ones,q,i)
    assert (q,i,ones)==(ENTER["S"],7,tape("XXOCOZX",-2)|{-6})
    assert ones=={-6,-2,0,3,4,5,7,10}
    return q,i,ones

def letters(a):
    # Encode a preorder depth sequence, hiding its final leaf.
    word, level = [], 0
    for d in a:
        assert 0 <= d <= level
        word.extend("C" * (level - d))
        word.append("O")
        level = d + 1
    return "".join(word[:-1])

def advance(a, H):
    """One mathematical step on a list of vertex depths; no tape operations."""
    n, d = len(a), a[-1]
    L = 2*n - 2 - d
    assert H > L
    if d == 0:
        return a[:-1], H
    j = n-2
    while a[j] >= d:
        j -= 1
    assert a[j] == d-1
    b = n-1-j
    whole, slack = divmod(H-L, 2*b)
    k = 0
    while k < b and 1 + 2*k - (a[j+k] - a[j]) <= slack:
        k += 1
    first_missed = 2*b if k == b else 2*k - (a[j+k] - a[j])
    next_H = L + 1 + 2*b*whole + first_missed
    assert next_H > H
    return a[:-1] + a[j:-1]*whole + a[j:j+k], next_H

def check_tape(ones, q, i, offset, a, H):
    word = letters(a)
    assert q == ENTER["S"] and (i-offset)%2 == 1
    passed = len(word) - (i-offset+1)//2
    assert passed in (0,2)
    if passed:
        assert word.endswith("OC")
        word = word[:-2] + "CO"  # processed O,C are 3,1
    assert {p for p in ones if p < offset} == ({-6} if offset == -2 else set())
    assert max(ones) <= offset+2*H+1
    for j,c in enumerate(word+"Z"+"X"*(H-len(word))):
        x=offset+2*j
        got=str(int(x in ones))+str(int(x+1 in ones))
        assert got==CODE[c] or (c=="O" and j<len(word)-passed and got==CODE["X"])

def round_bits(ones,q,i,offset,a,H):
    check_tape(ones,q,i,offset,a,H)
    b,next_H=advance(a,H)
    if a == [0]:
        assert offset == 0
        for num in range(1,32):
            q,i=bit(ones,q,i)
            if q<0:break
        assert (num,q,i,ones)==(16,-1,1,tape("CC"+"X"*(H+1),-4)), (num,q,i,ones)
        return q,i,num,[],H
    for k in range(200000):
        if q==ENTER["T"]:
            assert (i-offset)%2==1
            if i not in ones or i-1 not in ones:
                break
        q,i=bit(ones,q,i)
    else:
        raise AssertionError("round cap")
    fused=i-1 in ones
    for j in range(1,13):
        q,i=bit(ones,q,i)
        if q==ENTER["S"]:break
    assert j==(6 if fused else 2)
    assert i==offset+2*len(letters(b))-1-(4 if fused else 0)
    check_tape(ones,q,i,offset,b,next_H)
    return q,i,k+j,b,next_H

def direct(a,H,shadow):
    it=iter(shadow)
    word="".join(next(it) if c=="O" else c for c in letters(a))
    ones=tape(word+"Z"+"X"*(H-len(word)))
    round_bits(ones,ENTER["S"],2*len(word)-1,0,a,H)

def small():
    cases = 0
    forests = [[0]]
    for _ in range(5):
        for a in forests:
            L = len(letters(a))
            for s in product("OX", repeat=len(a)-1):
                for m in [1, 2, 3, 4, 5, 10]:
                    direct(a, L+m, s)
                    cases += 1
        forests = [a + [d] for a in forests for d in range(a[-1]+2)]
    print(f"{cases} binary rounds including arbitrary shadow marks OK")

def normal_values(depths):
    """CNF as a tuple of exponents, with duplicates for coefficients and () for zero."""
    def tree(i, d):
        assert depths[i] == d
        i += 1
        children = []
        while i < len(depths) and depths[i] > d:
            i, value = tree(i, d+1)
            children.append(value)
        assert all(a >= b for a, b in zip(children, children[1:]))
        return i, tuple(children)
    i, roots = 0, []
    while i < len(depths):
        i, index = tree(i, 0)
        roots.append(index)
    return roots

def moves(ones,q,i,n):
    for _ in range(n):
        q,i=bit(ones,q,i)
    return ones,q,i

def relay():
    # First terminal. The single extra one is bit -4, origin = 0.
    for n in [1,2,3,5,20,59,300]:
        initial=tape("XZ"+"X"*n,-4)
        if n >= 2:
            # Start at the last root before S and A turn its separator into X.
            before=tape("XZZ"+"X"*(n-1),-4)
            assert moves(before,ENTER["S"],-1,8)==(initial,ENTER["T"],-1)
        a,q,i=moves(initial,ENTER["T"],-1,15)
        assert (a,q,i)==(tape("CC"+"X"*n,-4),ENTER["K"],-4)
        for j in range(n):
            a,q,i=moves(a,q,i,10)
            assert (a,q,i)==(tape("X"*(j+1)+"CC"+"X"*(n-1-j),-4),ENTER["K"],-4+2*(j+1))
        a,q,i=moves(a,q,i,11)
        assert (a,q,i)==(tape("X"*(n+1)+"ZX",-4),ENTER["S"],-4+2*(n+1)-1)
        # The second terminal has an empty left context.
        a,q,i=moves(tape("X"*n),ENTER["T"],-1,8)
        assert (a,q,i)==(tape("CC"+"X"*n,-4),-1,1)
    # A small alternative first forest reaches the actual restart in full.
    z,h=[0,1,2],3
    a,q,i=tape("OOZX",-2)|{-6},ENTER["S"],1
    for _ in range(24):
        if z==[0]:
            break
        q,i,_,z,h=round_bits(a,q,i,-2,z,h)
    assert z==[0] and h==12
    a,q,i=moves(a,q,i,8+10*(h+1)+26)
    check_tape(a,q,i,-6,list(range(h+3)),h+3)
    print("Relay prefix, 10-step shift, 11-step exit and final halt OK")

def bridge():
    q,i,ones=seed()
    a,h=[0,1,2,2,3],6
    total=187
    for r in range(600):
        assert len(a)<=130 and h<=210
        q,i,cost,a,h=round_bits(ones,q,i,-2,a,h)
        total+=cost
    print(f"187-step seed, 600 rounds, {total} steps in total, h={h}, {len(a)} vertices")
    assert (h,len(a))==(180,80)
    assert [j for j,d in enumerate(a) if d==0][:6]==[0,4,8,18,26,31]
    assert a[:8]==[0,1,2,2,0,1,2,1]
    assert all(a[p:p+4]==[0,1,1,1] for p in (8,18,26))
    z=()
    assert normal_values(a[:8])==[((z,z),),((z,),z)]
    assert total==574657
    assert [j for j,d in enumerate(a) if d==0][:10]==[0,4,8,18,26,31,35,39,43,47]
    for p,k in [(8,9),(18,7),(26,4),(31,3),(35,3),(39,3),(43,3)]:
        assert a[p:p+1+k]==[0]+[1]*k
    # The main theorem needs just the first tree and two width estimates.
    assert normal_values(a[:4]) == [((z, z),)]
    assert a[18:22] == a[8:12] == [0, 1, 1, 1]
    k = (h - 2*18) // 6
    assert k == 24 and 5**11 > 10*4**11
    width = 2*18 + (6*5**k + 4**k - 1) // 4**k
    assert (width - 2*8) // 6 >= 100
    threshold = max(2048, 32*(100+2)*(4+4))
    assert threshold == 26112 < 6*10**9
    assert 5**100 > 10**9 * 4**100
    assert 101*2**101 - 1 > 1024
    print(f"Input 100: first tree index and width threshold {threshold} OK")

    # Section 6 of the shared forest proof. Never construct the tower itself.
    cuts = (59, 55, 51, 47, 43, 39, 35, 31, 26, 18, 8)
    assert all(a[p:p+4] == [0, 1, 1, 1] for p in cuts)
    assert all(p-q >= 4 for p,q in zip(cuts,cuts[1:]))
    assert h - 2*cuts[0] >= 8
    width = h
    for p, expected in zip(cuts[:2], (368, 440891), strict=True):
        k = (width - 2*p) // 6
        assert 1 <= k <= 43
        width = 2*p - 30 + (30*5**k + 4**k - 1) // 4**k
        assert width == expected
    k = (width - 2*cuts[2]) // 6
    assert k == 73464 > 11*(100 + 4)
    assert (10**4*10 - 2*max(cuts)) // 6 >= 11*(10+4)
    assert 2 + len(cuts[3:-3]) == 7 and cuts[-4:] == (31, 26, 18, 8)
    assert 32*2*(31+4) < 10**4
    print("Tower inputs 10^^7 and 10^^10: prefix and integer checks OK")

    # First step, depth reduction and integer estimates for the second run.
    assert 6*5**170>64*(6*171)**2*4**170
    assert 5*171**2>4*172**2
    for p in range(4,63):
        Q=list(range(p))
        assert advance(Q+[p],p+1)==(Q+[p-1],p+3)
        for e in range(2,p):
            b,new_h=advance(Q+[e],2*p-e+2)
            assert b[:p+2]==Q+[e-1,e] and new_h>2*p-e+2
    print("Long-chain steps and inequalities OK")

if __name__=="__main__":
    bbchallenge()
    local()
    relay()
    small()
    bridge()
