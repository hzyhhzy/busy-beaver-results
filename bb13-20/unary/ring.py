"""A clockwise, append-one-or-two implementation of the Cap forest.
On a circular tape each operation replaces the first character by the
word it emits (length one or two) and moves on to the next original cell.
"""
from collections import deque
from itertools import product

SYMBOLS = "ocOC.t#"
HALT = "halt"
START = "scan"
RULES = {}


def rule(state, read, dst, write=None):
    for b in read:
        assert b in SYMBOLS and (state, b) not in RULES
        value = b if write is None else write
        assert 1 <= len(value) <= 2 and all(k in SYMBOLS for k in value)
        RULES[state, b] = value, dst


# Match one pair at a time. t marks a trial opening.
rule("scan", "OC", "scan")
rule("scan", "o", "trial", "t")
rule("scan", ".", "root")
rule("trial", "OC", "trial")
rule("trial", "o", "move", "t")
rule("trial", "c", "match", "C")
rule("trial", ".", "parent", "CO")
rule("move", "ocOC.#", "move")
rule("move", "t", "again", "o")
rule("again", "OC", "again")
rule("again", "t", "trial")
rule("match", "ocOC.#", "match")
rule("match", "t", "home", "O")
rule("home", "ocOC.", "home")
rule("home", "#", "scan")

# Emit C O on reaching the first spare cell in trial.
# Move the boundary between normal (oc) and marked (OC) letters.
rule("parent", ".", "parent")
rule("parent", "#", "before")
rule("before", "oO", "before", "o")
rule("before", "C", "before", "c")
rule("before", "t", "next", "o")
rule("next", ".#oc", "next")
rule("next", "O", "putO", "o")
rule("next", "C", "putC", "c")
for b in "OC":
    rule("put" + b, "OC", "put" + b)
    rule("put" + b, ".", "next", b)
rule("putO", "#", "next", "O#")
rule("putC", "#", "trim")

# No parent. Treat the last explicit opening as the new implicit leaf.
rule("root", ".", "root")
rule("root", "#", "trim")
rule("trim", "oO", "tail", "t")
rule("trim", ".", HALT)
rule("tail", "cC", "tail", "c")
rule("tail", "oO", "change", "t")
rule("tail", ".#", "last")
rule("change", "ocOC.#", "change")
rule("change", "t", "find", "o")
rule("find", "c", "find")
rule("find", "t", "tail")
rule("last", "oc.#", "last")
rule("last", "t", "release", ".")
rule("release", "c.", "release", ".")
rule("release", "#", "scan")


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
    stream = w + "c" + block * (3 + h // len(block))
    j = stream.index("c", h+1)
    return stream[:stream.rindex("o", 0, j)], j


def check_round(w, h, log=None):
    state, ring = START, deque(w + "."*(h-len(w)) + "#")
    reference = spec(w, h)
    for i in range(70*(h+2)**2):
        if log is not None:
            log.add((state, ring[0]))
        state = step(state, ring)
        if state == HALT:
            assert reference is None
            return i+1
        if state == START and ring[-1] == "#" and not any(b in "OCt" for b in ring):
            u = "".join(ring)[:-1].rstrip(".")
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
