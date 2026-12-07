"""Finite checks for root-20. Run with Python >=3.10 and assertions enabled."""
from itertools import product
from pathlib import Path

if not __debug__:
    raise RuntimeError("run without -O")

# Physical codes for the unprocessed part. Throughout a scan these SAME
# 2-bit words have a different interpretation on the processed side.
CODE = {"O": "01", "C": "11", "X": "10", "Z": "00"}
ENTER = dict(S=12, P=13, B=11, R=3, K=5, A=17, F=19, T=4)
# Pair actions on physical words 00,01,10,11 in that order.
MACRO = {
    "S": "L 0RK 2RP 2RP 2LS",
    "P": "R 3RF 3RP 1LB 1RP",
    "B": "L 3RK 3LB 3LS 1LB",
    "R": "L - 3LR 2RK 1LR",
    "K": "R - 0RP - 2RA",
    "A": "R 2LT 3RA 3LR 1RA",
    "F": "R 0LB - 3LR -",
    "T": "L - 0LS 0LB 2LT",
}
def load():
    rows = []
    for line in Path(__file__).with_name("root-20.tm").read_text("ascii").splitlines():
        q, *cmds = line.split()
        assert int(q) == len(rows) and len(cmds) == 2
        row = []
        for cmd in cmds:
            assert cmd[0] in "01" and cmd[1] in "LR"
            dst = -1 if cmd[2:] == "H" else int(cmd[2:])
            assert -1 <= dst < 20
            row.append((int(cmd[0]), 1 if cmd[1] == "R" else -1, dst))
        rows.append(row)
    assert len(rows) == 20
    return rows

TABLE = load()

def bbchallenge():
    raw = Path(__file__).with_name("root-20.bbchallenge.txt").read_text("ascii").strip()
    blocks = raw.split("_")
    assert len(blocks) == 20
    for pair, row in zip(blocks, TABLE, strict=True):
        assert len(pair) == 6
        for j, (write, delta, dst) in enumerate(row):
            symbol, direction, state = pair[3*j:3*j+3]
            assert symbol == str(write) and direction == ("R" if delta == 1 else "L")
            assert state == ("Z" if dst == -1 else chr(65+dst))
    print("40 BBChallenge transitions OK")

def bit(ones, q, i):
    assert 0 <= q < 20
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
    assert cases == 26
    for a in (1, 2, 10, 100):
        ones=tape("Z"+"X"*a)
        q,i=ENTER["K"],0
        for _ in range(2):
            q,i=bit(ones,q,i)
        assert (q, i, ones) == (-1, 2, tape("O"+"X"*a))
    # Compare the b=1 shortcut with normal completion followed by a full match.
    for name,word,h,num in [("T","XCXXX",5,6),("S","XCZXX",3,10)]:
        ones,q,i=tape(word),ENTER[name],h
        for _ in range(num):
            q,i=bit(ones,q,i)
        assert (ones,q,i)==(tape("COZXX"),ENTER["S"],-1)
    print("26 pair actions, fused matching and K on 00 OK")

def seed():
    q,i,ones=0,0,set()
    for _ in range(232):
        q,i=bit(ones,q,i)
    assert (q,i,ones)==(ENTER["S"],2,tape("OXOXXCXZXX",-11))
    assert ones=={-10,-9,-6,-5,-3,-1,0,1,5,7}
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
    assert not any(p<offset or p>offset+2*H+1 for p in ones)
    for j,c in enumerate(word+"Z"+"X"*(H-len(word))):
        x=offset+2*j
        got=str(int(x in ones))+str(int(x+1 in ones))
        assert got==CODE[c] or (c=="O" and j<len(word)-passed and got==CODE["X"])

def round_bits(ones,q,i,offset,a,H):
    check_tape(ones,q,i,offset,a,H)
    b,next_H=advance(a,H)
    if a in ([0], [0,0]):
        for num in range(1,100):
            q,i=bit(ones,q,i)
            if q==-1:break
        else:raise AssertionError("terminal cap")
        want=tape("O"+"X"*H,offset)
        if a==[0,0]:
            want|={offset-2,offset-1}
        assert (i,ones)==(offset+2,want)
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

def coefficient_norm(cnf):
    """Largest coefficient, including coefficients inside exponents."""
    from itertools import groupby
    return max((max(sum(1 for _ in run), coefficient_norm(e))
                for e, run in groupby(cnf)), default=0)

def upper_checkpoint(a, h, total, alpha, beta):
    """Finite hypotheses used in upper.zh-CN.md. No enormous FGH values needed."""
    assert total + 32*h + 100 < 10**6
    assert a[16] == 0 and max(a[16:]) == 3
    zero = ()
    one = (zero,)
    theta3 = (((one,),),)
    theta4 = (theta3,)
    assert theta3 + (zero,) < beta and beta + (zero,) < alpha
    assert alpha + (zero,) < theta4
    for index in (theta3, beta, alpha):
        assert coefficient_norm(index + (zero,)) <= 2
    def f2(x):
        return (x+1)*2**(x+1)-1
    assert f2(f2(2)) == 402653183 > 10**6
    print("Upper bound checkpoint, suffix depth and coefficient norms OK")

def after_200():
    a,H=[0,1,2,3,4,4,5],9
    q,i,ones=seed()
    total=232
    for r in range(200):
        assert len(a)<=100 and H<=200
        q,i,cost,a,H=round_bits(ones,q,i,-11,a,H)
        if r==0:assert (a,H)==([0,1,2,3,4,4,4],10)
        total+=cost
    assert (total,H,len(a))==(200014,178,89)
    return total,H,a,q,i,ones

def bridge():
    total,H,a,_,_,_=after_200()
    roots=[j for j,d in enumerate(a)if d==0]
    assert roots[:6]==[0,8,16,22,28,32]
    pref="01234432"+"01234332"+"012332"+"012322"+"0123"
    assert a[:32]==list(map(int,pref))
    zero = ()
    one, two = (zero,), (zero, zero)
    # The deepest nontrivial sums are omega^2 + 1 and omega + 2.
    alpha = (((two, zero), zero),)
    beta = (((one, zero, zero), zero),)
    assert normal_values(a[:16]) == [alpha, beta]
    assert normal_values(a[:6]) == [(((two,),),)]
    assert normal_values(a[:5]) == [(((one,),),)]
    upper_checkpoint(a, H, total, alpha, beta)
    print(f"232-step seed, 200 rounds, {total} steps in total, H={H}, {len(a)} vertices")
    # The main theorem uses only two four-vertex trees and the first root.
    assert normal_values(a[:8]) == [alpha]
    assert a[22:26] == a[16:20] == [0, 1, 2, 3]
    k = (H - 2*22) // 6
    assert k == 22 and 5**11 > 10*4**11
    width = 2*22 + (6*5**k + 4**k - 1) // 4**k
    assert (width - 2*16) // 6 >= 100
    threshold = max(2048, 32*(100+2)*(8+4))
    assert threshold == 39168 < 6*10**9
    assert 5**100 > 10**9 * 4**100
    print(f"Input 100: first tree index and width threshold {threshold} OK")

    # Section 6 of forest.zh-CN.md. Compute only the small exact powers.
    cuts = (71, 66, 58, 48, 44, 37, 32, 28, 22, 16, 8)
    for p in cuts:
        assert p+4 <= len(a) and a[p] == 0 and min(a[p+1:p+4]) > 0
    assert all(p-q >= 4 for p,q in zip(cuts,cuts[1:]))
    assert H - 2*cuts[0] >= 8
    width = H
    for p, expected in zip(cuts[:3], (227, 955, 886365947307517), strict=True):
        k = (width - 2*p) // 6
        assert 1 <= k <= 139
        width = 2*p - 30 + (30*5**k + 4**k - 1) // 4**k
        assert width == expected
    k = (width - 2*cuts[3]) // 6
    assert k == 147727657884570 > 11*(10**10 + 4)
    # Each subsequent cut raises the tower height by one.
    assert (10**4*10 - 2*max(cuts)) // 6 >= 11*(10+4)
    assert 3 + len(cuts[4:-1]) == 9 and cuts[-2:] == (16, 8)
    assert 32*2*(16+4) < 10**4
    print("Tower inputs 10^^9 and 10^^10: prefix and integer checks OK")

if __name__=="__main__":
    bbchallenge()
    local()
    small()
    bridge()
    import verify_runtime
    verify_runtime.count_checks(*verify_runtime.checkpairs())
