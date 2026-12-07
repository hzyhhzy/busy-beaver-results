"""Read the BBChallenge text directly and compare every small action of the hits."""

from pathlib import Path
from collections import Counter
import sys

if not __debug__:
    raise RuntimeError("please enable Python assertions")

ORDER = "NOSEGBPFQRUHKLCMJTDIA"
raw = (
    Path(__file__)
    .resolve()
    .parents[1]
    .joinpath("relay-21.bbchallenge.txt")
    .read_text("ascii")
    .strip()
    .split("_")
)


def encode(row, bit):
    w, d, q = raw[ord(row) - 65][3 * bit : 3 * bit + 3]
    return 3 if q == "Z" else 4 * (1 + ORDER.index(q)) + 2 * int(w) + (d == "R")


ref = tuple(encode(q, k) for q in ORDER for k in range(2))
assert ref == tuple(
    map(
        int, Path(__file__).with_name("baseline.in").read_text().splitlines()[0].split()
    )
)
assert ref[41] == 3 and ref.count(3) == 1


def actions(tab):
    # Run a pair until its first exit. The next action can establish a new
    # alignment. A or M at entry denotes a one-bit action.
    for state in [*range(8), 15, 20]:
        size = 1 if state >= 8 else 2
        for digit in range(1 << size):
            v = digit
            pos = int(state in (0, 2, 3, 7))
            q = state
            for i in range(1, 169):
                k = size - 1 - pos
                a = tab[2 * q + ((v >> k) & 1)]
                v ^= (((v >> k) ^ (a >> 1)) & 1) << k
                pos += 2 * (a & 1) - 1
                q = a // 4 - 1
                if q < 0 or not 0 <= pos < size:
                    yield (ORDER[state] + str(digit)), (v, pos, q), i
                    break
            else:
                raise AssertionError("cycle in small action")


def startup(tab, st, steps):
    b = set()
    x = 0
    q = st
    for _ in range(steps):
        a = tab[2 * q + (x in b)]
        assert a >= 4
        (b.add if a & 2 else b.discard)(x)
        x += 2 * (a & 1) - 1
        q = a // 4 - 1
    return q, x, b


ref_actions = {key: (out, L) for key, out, L in actions(ref)}
assert len(ref_actions) == 36
assert all(out[-1] in (*range(8), 15, 20, -1) for out, _ in ref_actions.values())
ref_launch = startup(ref, 20, 1420)


def report(fn):
    results = Counter()
    seen = set()
    for line in Path(fn).read_text().splitlines():
        meta, row = line.split("|")
        d, st, tm, _, _ = map(int, meta.split())
        tab = tuple(map(int, row.split()))
        changes = [
            ORDER[j // 2]
            + str(j % 2)
            + "="
            + str((v >> 1) & 1)
            + "LR"[v % 2]
            + (ORDER[v // 4 - 1] if v >= 4 else "Z")
            for j, v in enumerate(tab)
            if v != ref[j]
        ]
        assert len(changes) == d and len(tab) == 42 and tab.count(3) == 1
        assert tab not in seen
        seen.add(tab)
        same_launch = startup(tab, st, tm) == ref_launch
        ds = {}
        for k, out, L in actions(tab):
            prev, old_length = ref_actions[k]
            if prev != out:
                ds[k] = (prev, out)
            elif old_length != L:
                ds[k] = old_length - L
        slowest = (
            st == 20
            and same_launch
            and tm <= 1420
            and all(isinstance(z, int) and z >= 0 for z in ds.values())
        )
        results[d, slowest] += 1
        print(
            st, tm, " ".join(changes) or "baseline", ds, "ok" if slowest else "inspect"
        )
        assert slowest and (not d or tm < 1420)
    if Path(fn).name in ("hits2.txt", "hits3.txt"):
        expected = Counter({(0, True): 1, (1, True): 2, (2, True): 2})
        if Path(fn).name == "hits3.txt":
            expected[3, True] = 1
        assert results == expected
    print(fn, sorted(results.items()))


if __name__ == "__main__":
    for path in sys.argv[1:] or [
        Path(__file__).with_name(name) for name in ("hits2.txt", "hits3.txt")
    ]:
        report(path)
