"""A clockwise, finite-state implementation of the Cap forest.
On a circular tape each operation replaces the first character by the
word it emits (length zero to two) and moves on to the next original cell.
"""
from collections import deque
from itertools import product

SYMBOLS = "ocOC.#"
HALT = "halt"
START = "scan"
RULES = {}


def rule(state, read, dst, write=None):
    for b in read:
        assert b in SYMBOLS and (state, b) not in RULES
        value = b if write is None else write
        assert 0 <= len(value) <= 2 and all(k in SYMBOLS for k in value)
        RULES[state, b] = value, dst


# The word is .^q C reverse(D) #. C is already matched.
rule("scan", ".OC", "scan")
rule("scan", "c", "seek", "C")
rule("seek", "Oc", "seek")
rule("seek", "o", "clean", "O")
rule("scan", "#", "trim")
rule("scan", "o", "sendO")

# Emit the first O unconditionally. Read X, emit the previous letter,
# remember X. The following rounds consume one spare dot when writing
# C if available. With no dot, the next C is discarded.
for b in "OC":
    rule("send"+b, "oc", "send"+b)
    rule("send"+b, "#", "payC" if b=="C" else "shiftO")

    rule("shift"+b, ".", "shift"+b)
    for c in "OC":
        rule("shift"+b, c, "shift"+c, b)
        rule("shift"+b, c.lower(), "send"+b, b.lower()+c.lower())
rule("payC", ".", "shiftC", "")
rule("payC", "C", "trim", ".")
rule("payC", "O", "clean", "C")

rule("trim", ".C", "trim", ".")
rule("trim", "O", "clean", "C")
rule("trim", "#", HALT)
rule("clean", "oO", "clean", "o")
rule("clean", "cC", "clean", "c")
rule("clean", "#", "scan")


def step(state, ring):
    value, dst = RULES[state, ring.popleft()]
    ring.extend(value)
    return dst


def is_prefix(w):
    level = 0
    for b in w:
        level += 1 if b == "o" else -1
        if level < 0:
            return False
    return True


def spec(w, h):
    # Independently compute the cyclic prefix, ignoring all markers.
    assert is_prefix(w) and len(w) < h
    stack = []
    for j, b in enumerate(w):
        if b == "o":
            stack.append(j)
        else:
            stack.pop()
    if not stack:
        if not w:
            return None
        return w[:w.rindex("o")], h
    block = w[stack[-1]:] + "c"
    stream = w + "c" + block * (3 + 2*h // len(block))
    j = len(w)+1
    for _ in range(h-len(w)):
        j = stream.index("c", j)+1
    j -= 1
    return stream[:stream.rindex("o", 0, j)], j


def check_round(w, h, log=None):
    state, ring = START, deque("."*(h-len(w)-1) + "C" + w[::-1] + "#")
    reference = spec(w, h)
    for i in range(70*(h+2)**2):
        if log is not None:
            log.add((state, ring[0]))
        state = step(state, ring)
        if state == HALT:
            assert reference is None
            return i+1
        if state == START and ring[-1] == "#" and ring.count("C")==1 and "O" not in ring:
            u = "".join(ring)[:-1].lstrip(".")
            assert u[0]=="C"
            u = u[1:][::-1]
            assert "." not in u and (u, len(ring)-1) == reference
            return i+1
    raise AssertionError((w,h,state,ring))


def check(maxlen=10):
    total = ticks = 0
    log = set()
    for k in range(maxlen+1):
        for chars in product("oc", repeat=k):
            w = "".join(chars)
            if not is_prefix(w):
                continue
            for spare in (1, 2, 3, 6, 17):
                ticks += check_round(w, len(w)+spare, log)
                total += 1
    print("rounds", total, "clockwise steps", ticks, "covered", len(log), "/", len(RULES))
    print("unseen", sorted(set(RULES) - log))


if __name__ == "__main__":
    check()
