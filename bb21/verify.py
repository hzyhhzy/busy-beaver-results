"""Check both formats of the 21-state table and its local transitions."""

from pathlib import Path
from itertools import product

if not __debug__:
    raise RuntimeError("use Python with assertions enabled")
RAW = Path(__file__).with_name("relay-21.bbchallenge.txt").read_text("ascii").strip()
ROLES = "SPBRKAFT"
# Right-going states enter on the leftmost bit of a pair.
LEFT = "SBRT"
MACRO = [
    "0RK 2RP 2RP 2LS",
    "3RF 3RP 1LB 1RP",
    "3RK 3LB 3LS 1LB",
    "- 3LR 2RK 1LR",
    "- 0RP - 2RA",
    "2LT 3RA 3LR 1RA",
    "0LB - 3LR -",
    "- 0LS - 2LT",
]


def bits(w, left=0):
    return {
        left + 2 * i + j for i, c in enumerate(w) for j in (0, 1) if int(c) & (2 >> j)
    }


def step(b, q, x):
    w, d, q = table[q, int(x in b)]
    (b.add if w else b.discard)(x)
    return q, x + d


def run(b, q, x, n, lo=None, hi=None):
    for i in range(n):
        if lo is not None:
            assert lo <= x <= hi, (i, q, x, lo, hi)
        q, x = step(b, q, x)
    return b, q, x


def init(raw, order):
    global table, role
    role = dict(zip(ROLES, order))
    table = {}
    assert len(raw.split("_")) == 21
    for i, row in enumerate(raw.split("_")):
        assert len(row) == 6
        for j in (0, 1):
            w, d, s = row[j * 3 : j * 3 + 3]
            assert w in "01" and d in "LR" and (s == "Z" or "A" <= s <= "U")
            table[chr(65 + i), j] = (int(w), 1 if d == "R" else -1, s)
    assert sum(e[2] == "Z" for e in table.values()) == 1
    rows = Path(__file__).with_name("relay-21.tm").read_text("ascii").splitlines()
    assert len(rows) == 21
    for i, row in enumerate(rows):
        index, *actions = row.split()
        assert int(index) == i and len(actions) == 2
        for bit, action in enumerate(actions):
            w, dx, q = table[chr(65 + i), bit]
            dest = "H" if q == "Z" else str(ord(q) - 65)
            assert action == str(w) + ("R" if dx == 1 else "L") + dest
    print("Both machine files agree on all 42 transitions")
    for state, actions in zip(ROLES, MACRO):
        for c, action in enumerate(actions.split()):
            if action == "-":
                continue
            z = bits(str(c))
            x = int(state in LEFT)
            q = role[state]
            for n in range(1, 169):
                q, x = step(z, q, x)
                if x not in (0, 1):
                    break
            w, d, u = action
            assert (z, q, x) == (bits(w), role[u], -1 if d == "L" else 2)
    # T on 2: the fused move handles the last OC in its left context.
    assert run(bits("23222"), role["T"], 5, 8, 0, 5) == (bits("31022"), role["S"], -1)
    assert run(bits("23022"), role["S"], 3, 10, 0, 3) == (bits("31022"), role["S"], -1)


def block(initial, role_in, x, steps, result, role_out, y, lo, hi):
    b = bits(initial)
    expected = (bits(result), role.get(role_out, role_out), y)
    v = run(b, role[role_in], x, steps, lo, hi)
    assert v == expected, (initial, v, expected)


def advance(a, h):
    d = a[-1]
    if d == 0:
        return a[:-1], h
    p = len(a) - 2
    while a[p] >= d:
        p -= 1
    b = a[p:-1]
    assert b[0] == d - 1
    v = a[:-1]
    i = 0
    while True:
        y = b[i % len(b)]
        j = 2 * len(v) - y
        if j > h:
            return v, j
        v.append(y)
        i += 1


def letters(a):
    r = ""
    level = 0
    for d in a:
        assert 0 <= d <= level
        r += "3" * (level - d) + "1"
        level = d + 1
    return r[:-1]


def word_ok(b, q, x, a, h, base, control):
    w = letters(a)
    assert q == role["S"]
    assert x in (base + 2 * len(w) - 1, base + 2 * len(w) - 5)
    cut = len(w) if x == base + 2 * len(w) - 1 else len(w) - 2
    if cut != len(w):
        assert w.endswith("13")
        w = w[:-2] + "31"
    u = w + "0" + "2" * (h - len(w))
    assert 1 <= h - len(w)
    assert {v for v in b if v < base} == control
    assert max(b, default=base) <= base + 2 * h + 1
    for j, c in enumerate(u):
        k = base + 2 * j
        z = 2 * (k in b) + (k + 1 in b)
        assert z == int(c) or (j < cut and c == "1" and z == 2)


def one(b, q, x, a, h, base, control):
    v, g = advance(a, h)
    assert a not in ([0], [0, 0])
    for i in range(100000):
        if q == role["T"] and not (x - 1 in b and x in b):
            break
        q, x = step(b, q, x)
    else:
        raise ValueError("round cap")
    for j in range(1, 25):
        q, x = step(b, q, x)
        if q == role["S"]:
            break
    word_ok(b, q, x, v, g, base, control)
    return v, g, q, x, i + j


def test_small():
    cnt = 0
    level = [[0]]
    for _ in range(5):
        for a in level:
            if a in ([0], [0, 0]):
                continue
            w = letters(a)
            for mask in product("12", repeat=len(a) - 1):
                u = iter(mask)
                s = "".join(next(u) if c == "1" else "3" for c in w)
                for v in (1, 2, 4, 7):
                    b = bits("30" + s + "0" + "2" * v, -4)
                    one(b, role["S"], 2 * len(s) - 1, a, len(s) + v, 0, {-4, -3})
                    cnt += 1
        level = [a + [d] for a in level for d in range(a[-1] + 2)]
    print(f"{cnt} exact one-round checks on small forests")


def check():
    init(RAW, "NOSEGBPF")
    test_small()
    b, q, x = run(set(), "A", 0, 1420)
    a, h = [0] + [1] * 6 + [0, 1], 17
    assert (b, q, x) == (bits("30223231313131331022", -13), "N", 20)
    word_ok(b, q, x, a, h, -9, {-13, -12})
    tm = 1420
    for _ in range(600):
        a, h, q, x, dt = one(b, q, x, a, h, -9, {-13, -12})
        tm += dt
    assert (tm, h) == (423208, 136)
    assert a == [0] + [1] * 4 + ([0] + [1] * 3) * 8 + [0, 1] * 2 + [0] * 7
    assert tm + 32 * h + 100 < 10**6
    print("Blank tape -> 1420 steps -> J6 J1 -> 600 rounds:", tm, "steps, h =", h)

    def improve(h, p):
        k = (h - 2 * p) // 6
        return 2 * p - 30 + (30 * 5**k + 4**k - 1) // 4**k

    u = improve(h, 33)
    assert u == 386 and improve(u, 29) > 5 * 10**6
    assert 5**11 > 10 * 4**11
    assert improve(u, 29) == 5131737
    for p in range(5, 34, 4):
        assert a[p : p + 4] == [0, 1, 1, 1]
    print("Width checks:", u, improve(u, 29))
    # Reading the pair immediately preceding the final two isolated roots.
    for w, c, u, lo in [
        ("00030310", 83, "03203132", 1),
        ("00320310", 69, "03003132", 2),
    ]:
        block(w, "S", 9, c, u, "K", 8, lo, 15)
    block("00300310", "S", 9, 27, "00322022", "Z", 6, 5, 15)
    block("313222", "K", 0, 48, "232313", "K", 6, 0, 11)
    for suffix, k, w, x in [
        ("", 13, "2302", 3),
        ("2", 51, "232022", 5),
        ("22", 47, "232022", 5),
    ]:
        block("313" + suffix, "K", 0, k, w, "S", x, 0, 15)
    for h in range(4, 202):
        copies, r = divmod(h - 1, 3)
        d = "232" * copies + ("23" if not r else "232")
        end = "02" if not r else "022"
        for control, c, new in [("0003", 83, "032"), ("0032", 69, "030")]:
            j = c + 48 * copies + (13, 51, 47)[r]
            block(
                control + "0310" + "2" * (h - 2),
                "S",
                9,
                j,
                new + "0" + d + end,
                "S",
                7 + 2 * len(d),
                0,
                2 * h + 30,
            )
            assert h + 2 <= len(d + end) - 1 <= h + 3
        block("00300310" + "2" * (h - 2), "S", 9, 27, "003220" + "2" * h, "Z", 6, 5, 15)
        assert len(bits("003220" + "2" * h)) == h + 4
    print("Two comb relays and final halt: all read windows and suffixes OK")
    print("198 widths checked independently for each of the three controls")


if __name__ == "__main__":
    check()
