"""Finite checks for the two cofinal unary families. Run python cap/family.py."""
from pathlib import Path
from verify import (Tape, CORE, STANDARD, matches, check_small, prove_local,
                    next_round, parse, SWAP, advance)

CORE18 = "1RN1RI_0RP1RJ_1LQ0LQ_1LG0LG_0RI0RK_1LE1LH_1RM1LD_0LF0LF_1RB0RB_1RA0RA_1RB0RA_0LR1LF_0RR0RE_1LD0LQ_1RE1LL_1LN1LN_1RO1LC_1RZ0LL"
PUBLIC18 = Path(__file__).with_name("cap18.txt").read_text(encoding="ascii").strip()
SWAP18 = str.maketrans("AF", "FA")


def check_name(roles, public, perm):
    a = parse(roles)
    b = parse(public)
    assert len(a) == len(b)
    for (q, x), (y, d, r) in a.items():
        assert b[q.translate(perm), x] == (y, d, r.translate(perm))


def check_height():
    for n in range(4, 3000):
        m = n+64
        p = n+2
        h = m+(p+m)*(m-p-1)//2
        assert h == 62*n+2077 and h >= max(2048, 4*p)
        assert h*h >= 32*(n+2)*(p+4)
    for p in range(1, 65):
        for k in range(p, 0, -1):
            a = list(range(p))+[k]
            for gap in (1, 2, 3, 17):
                h = 2*p-k+gap
                b, g = advance(a, h)
                assert b[:p+1] == list(range(p))+[k-1]
                assert g > h


def start(public, perm, roles, m):
    # Offset 0 at the leftmost 1. State F on the penultimate 0.
    t = Tape("F".translate(perm), 2*m-3, "2"*m, public)
    a = list(range(m))
    h = m
    v = Tape("F", 2*m-3, "2"*m, roles)
    assert matches(v, 0, a, h)
    b, g = next_round(v, 0, a, h)
    for _ in range(v.steps):
        t.step()
    assert (t.q.translate(perm), t.p, t.t) == v.snapshot()
    assert b[:m] == a[:-1]+[m-2] and g > h
    return t.steps


def blank():
    rows = []
    for q in "ABCDEFGHIJKLMNOPQR":
        t = Tape(q, machine=PUBLIC18)
        while t.steps < 1000 and t.q != "Z":
            t.step()
        assert t.q == "Z"
        rows.append((t.steps, q))
    print("18-state blank, maximum over start states", max(rows))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Please run without -O")
    check_height()
    for roles, table, perm in ((CORE18, PUBLIC18, SWAP18), (CORE, STANDARD, SWAP)):
        check_name(roles, table, perm)
        steps = [start(table, perm, roles, m) for m in (2, 3, 6, 68, 100, 200, 1000)]
        print(len(roles.split("_")), "states", len(prove_local(machine=roles)),
              "local identities", check_small(machine=roles), "small steps",
              "first round costs", steps)
    blank()
