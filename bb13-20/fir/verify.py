"""Reproduce three 16-state binary blank starts. Python 3.9+, stdlib.
Run without -O. See README.zh-CN.md for the proof beyond finite tests.
The published machines and the working table are separately parsed and run.
"""
from fractions import Fraction
from itertools import product
from pathlib import Path
import sys

if not __debug__:
    raise RuntimeError("Run with assertions enabled")

HERE = Path(__file__).resolve().parent
BOREAL = '1RC0RC_1RD0RD_0LK1RA_1LF1RB_1RN1LF_1LE0LE_0LH1LH_1LO1LI_0RL1LG_1RZ0LI_1RD0LE_0LM0RA_1LJ0RB_0RL1RM_1RP1RJ_1RE0RE'
MAIN = '1RC0RC_1RD0RD_0LK1RA_1LF1RB_1RN1LF_1LE0LE_0LH1LH_1LO1LI_0RL1LG_1RZ0LI_1RD0LE_0LM0RA_1LJ0RB_0RL1RM_0RP1RJ_1LD1RP'
ALT = '1RC0RC_1RD0RD_0LK1RA_1LF1RB_1RN1LF_1LE0LE_0LH1LH_1LO1LI_0RL1LG_1RZ0LI_1RD0LE_0LM0RA_1LJ0RB_0RL1RM_1RP1RJ_1RD0RE'
ALPH = "ABCDEFGHIJKLMNOP"


def parse(s):
    parts = s.strip().split("_")
    assert len(parts) == 16
    entries = {}
    for q, row in zip(ALPH, parts):
        assert len(row) == 6
        for b in (0, 1):
            v, d, r = row[3*b:3*b+3]
            assert v in "01" and d in "LR" and r in ALPH + "Z"
            entries[q, b] = int(v), 1 if d == "R" else -1, r
    assert len(entries) == 32 and sum(r == "Z" for v, d, r in entries.values()) == 1
    return entries


def marks(s, left=0):
    return {i for i, x in enumerate(s, left) if x == "1"}


def public(name, s, order, flip):
    u = parse((HERE / name).read_text(encoding="ascii"))
    t = parse(s)
    assert sorted(order) == list(ALPH)
    change = dict(zip(order + "Z", ALPH + "Z"))
    for (p, b), (v, d, r) in t.items():
        assert u[change[p], b] == (v, d*flip, change[r])
    return u


def boot(name, s, order, flip, count, origin, header, fuel, pos, verbose):
    t = parse(s)
    u = public(name, s, order, flip)
    q, p, a = order[0], 0, set()
    r, x, c = "A", 0, set()
    slots = set()
    enters = []
    for i in range(count):
        if q == "O" and p not in a:
            enters.append((i, p))
        slots.add((q, int(p in a)))
        v, d, q = t[q, p in a]
        (a.add if v else a.discard)(p)
        p += d
        v, d, r = u[r, x in c]
        (c.add if v else c.discard)(x)
        x += d
        assert x == p*flip and r == ALPH[order.index(q)]
    assert (q, p, a) == ("J", pos, marks(pairs(header, fuel), origin))
    assert c == {k*flip for k in a}
    assert pos == origin + 2*len(header) - 1
    print(name, count, "steps on blanks, state/head", r, x, "ones", len(c),
          "distinct instructions", len(slots))
    if verbose:
        print("  Working coordinates", q, p, "header", header, "fuel", fuel)
        print("  Exceptional O0 visits", enters)
    return t


def pairs(w, f=0):
    return "".join(x + "1" for x in w) + "10"*f


def windows():
    yield "J", "01", 1, "J", "10", -1
    yield "J", "11", 1, "G", "10", -1
    yield "J", "0", 0, "Z", "1", 1
    for a, b in product("01", repeat=2):
        tail = pairs(a+b)
        yield "G", "11"+tail, 5, "G", "11"+tail, -1
        yield "G", "01"+tail, 5, "A", "00"+tail, 2
        yield "E", a+"0"+b+"1", 1, "AB"[int(b)], a+"1"+b+"0", 4
    for a in "01":
        y = str(1-int(a))
        for p in "AB":
            yield p, a+"1", 0, p, y+"1", 2
        yield "E", y+"1", 1, "E", a+"1", -1
    yield "A", "10", 0, "E", "01", -1
    yield "A", "00", 0, "E", "00", -1
    yield "B", "10", 0, "E", "11", -1
    yield "B", "00", 0, "E", "01", -1
    yield "E", "0000", 1, "J", "0110", 1


def local(t):
    used = set()
    for q, w, i, r, s, j in windows():
        a, p = marks(w), i
        for _ in range(20):
            assert 0 <= p < len(w)
            used.add((q, int(p in a)))
            b, d, q = t[q, p in a]
            (a.add if b else a.discard)(p)
            p += d
            if (q, p, a) == (r, j, marks(s)):
                break
        else:
            raise AssertionError((w, i, r, s, j))
    assert set(t) - used == {("O", 0), ("P", 0), ("P", 1)}
    return len(list(windows()))


def bitstep(w, h):
    assert w.endswith("1") and len(w) <= h
    r = len(w)-1
    l = r-3
    while l >= 0 and w[l] == "1":
        l -= 3
    block = ("000"+w)[l+3:r+3]
    s = (w[:r] + block*((h-r+len(block)-1)//len(block)))[:h]
    return s.rstrip("0"), h+1+block.count("1")


def encode(digits):
    return "".join(("1"*i).ljust(3, "0") for i in digits).rstrip("0")


def digits_next(a, h):
    k = a[-1]
    assert k and h >= 3*(len(a)-1)+k
    j = len(a)-1
    while j and a[j-1] >= k:
        j -= 1
    b = a[j:-1]+[k-1]
    q, r = divmod(h, 3)
    n = q+(r != 0)-j
    v = a[:j] + (b*((n+len(b)-1)//len(b)))[:n]
    if r:
        v[-1] = min(v[-1], r)
    while v and not v[-1]:
        v.pop()
    return v, h+1+sum(b)


def play(t, prefix, a, h, trips, verbose=False):
    # Final three 0s of prefix are this phase's guards. The rest is frozen.
    assert prefix.endswith("000")
    s = encode(a)
    assert h >= len(s)
    t0 = pairs(prefix+s, h-len(s))
    tape = bytearray(t0, "ascii") + b"0"*50000
    p = 2*(len(prefix)+len(s))-1
    q = "J"
    steps = 0
    for i in range(trips):
        if not a:
            break
        b, g = digits_next(a, h)
        s, g2 = bitstep(s, h)
        assert s == encode(b) and g == g2
        target = pairs(prefix+s, g-len(s))
        dest = 2*(len(prefix)+len(s))-1
        sent = False
        high = len(target)
        for k in range(1, 50*(h+5)**2):
            assert 2*(len(prefix)-3) <= p < high+6 <= len(tape)
            v, d, q = t[q, tape[p]-48]
            tape[p] = 48+v
            p += d
            if q == "A":
                sent = True
            if sent and q == "J" and p == dest:
                break
        else:
            raise AssertionError((a, h, b, g))
        assert tape[:high] == target.encode("ascii") and tape[high:high+6] == b"000000"
        steps += k
        a, h = b, g
        if verbose and ((i+1) & i == 0 or i+1 == trips):
            print("  Round", i+1, "steps", steps, "width", h, "logical length", len(s),
                  "prefix", "".join(map(str, a[:24])))
    if not a and prefix == "000":
        for _ in range(13):
            assert -1 <= p <= 5
            v, d, q = t[q, 0 if p == -1 else tape[p]-48]
            if p >= 0:
                tape[p] = 48+v
            p += d
        assert q == "Z" and p == 0 and v == 1
        assert tape[:2*(h+3)] == b"10"*(h+3)
    return a, h, steps


def checks(t, alt, verbose):
    assert local(t) == local(alt) == 26
    print("All 26 exact local windows checked for each table")
    n = 0
    for size in range(1, 5):
        for w in product(range(4), repeat=size):
            if w[-1] == 0:
                continue
            for fuel in (0, 1, 2, 3, 5, 9):
                play(t, "000", list(w), 3*(size-1)+w[-1]+fuel, 1)
                n += 1
    print("Three-way checks (raw tape, bits, digits)", n)
    for a in ([1], [1, 1], [1, 1, 1], [2], [3]):
        w, g, k = play(t, "000", a, len(encode(a)), 256)
        assert w == []
        if verbose:
            print("  Halt check", a, "final width", g, "steps including halt", k+13)

    # Rightmost segment of the actual blank-start tape.
    pre = "0"*12+"1"*15+"0"*11
    a, h, steps = play(t, pre, [3, 2], 21, 128, verbose)
    assert (len(encode(a)), h) == (421, 432)
    assert a[:14] == [int(c) for c in "31313122110313"]
    print("Fir16 at step", 8179+steps, "right-side width", h, "length", len(encode(a)))
    # The other candidate enters a single aligned phase.
    b, g, k = play(alt, "000", [3,3,3,3,1,3,3,3,3,1], 71, 128, verbose)
    assert g == 489 and b[:13] == [int(c) for c in "3333133330333"]
    print("Ice16 at step", 13668+k, "width", g, "length", len(encode(b)))
    return steps, k


def bounds():
    r = Fraction(7, 6)
    def lower(z):
        return (6*r**(z//9))//1
    # Cut after 11 columns, then erase the first three columns.
    first = lower(432-33)
    second = lower(first)
    assert first > 5200 and second > 10**38
    alt = lower(489-30)
    assert alt > 4096 and lower(alt-15) > 10**38
    j = 4096//18
    assert 6*r**j > (18*(j+1))**2 and r*(j+1)**2 > (j+2)**2
    first_b = lower(492-60)
    assert first_b == 9808 and lower(first_b-30) > 10**72
    print("Boreal16 first width bound", first_b, "second", lower(first_b-30))
    assert 10**72 > 64*(10**60+2)*(12+10)
    assert 10**38 > 64*(10**30+2)*(8+10)
    print("Width estimates", first, second, "alternate first", alt)


def main():
    verbose = "--verbose" in sys.argv
    t0 = boot("boreal16.txt", BOREAL, "OPJEINFLGMAHBCDK", 1, 51720, -15,
              "000"+"1"*28+"00"+"1"*28, 86, 106, verbose)
    assert local(t0) == 26
    a, g, elapsed = play(t0, "000", [3]*9+[1]+[3]*9+[1], 144, 5, verbose)
    assert g == 492 and len(encode(a)) == 324
    assert a[:23] == [3]*9+[1]+[3]*9+[0,3,3,3]
    print("Boreal16 at step", 51720+elapsed, "width", g, "length", len(encode(a)))
    t = boot("fir16.txt", MAIN, "FENLMAJBCIDKGHOP", -1, 8179, -16,
             "0"*12+"1"*15+"0"*11+"1"*5, 16, 69, verbose)
    alt = boot("ice16.txt", ALT, "OPJDEIFBNLGMAHCK", 1, 13668, -13,
               "000"+"1"*13+"00"+"1"*13, 43, 48, verbose)
    assert checks(t, alt, verbose) == (129866, 152348)
    bounds()
    print("Finite checks passed. General halting and growth are proved in README.zh-CN.md.")


if __name__ == "__main__":
    main()
