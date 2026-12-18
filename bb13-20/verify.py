"""Check the published tables and run the bounded proofs in separate interpreters."""
import argparse
from hashlib import sha256
from pathlib import Path
import subprocess
import sys

BASE = Path(__file__).resolve().parent
TABLES = {
    13: ("records/stack13", 48),
    14: ("records/delay14", 95),
    15: ("worm/dawn15", 26),
    16: ("fir/boreal16", 63),
    17: ("records/column17", 42),
    18: ("records/column18", 43),
    19: ("records/column19", 30),
    20: ("parity/parity20", 76),
}
CHECKS = (
    "records/eight12.py",
    "records/counter12.py",
    "records/stack13.py",
    "records/delay14.py",
    "records/nine14.py",
    "records/reference.py",
    "records/columns.py",
    "worm/dawn.py",
    "worm/dawn_compare.py",
    "worm/dawn_bounds.py",
    "fir/verify.py",
    "fir/compare.py",
    "fir/bounds.py",
    "fir/lanes.py",
    "cap/verify.py",
    "cap/family.py",
    "cap/sparse.py",
    "parity/verify.py",
    "intervals.py",
    "clock/check.py",
    "ladder/verify.py",
    "unary/check.py",
    "unary/check_short.py",
)
SNAPSHOT_SHA256 = "01bcbd9540efef940931ac57ad0b5e6ba660bd9cc94141742d8c6f2cb710d651"


def decode(code, n):
    rows = code.split("_")
    assert len(rows) == n and all(len(row) == 6 for row in rows)
    table = []
    for row in rows:
        pair = []
        for move in (row[:3], row[3:]):
            w, d, q = move
            assert w in "01" and d in "LR" and (q == "Z" or 0 <= ord(q) - 65 < n)
            pair.append(move[:2] + ("H" if q == "Z" else str(ord(q) - 65)))
        table.append(pair)
    assert sum(move.endswith("H") for pair in table for move in pair) == 1
    return table


def coverage(table):
    """Number of steps until all working states have been entered once."""
    seen, ones, q, i = set(), set(), 0, 0
    for step in range(1001):
        seen.add(q)
        if len(seen) == len(table):
            return step
        move = table[q][int(i in ones)]
        if move[0] == "1":
            ones.add(i)
        else:
            ones.discard(i)
        i += 1 if move[1] == "R" else -1
        q = int(move[2:])
    raise AssertionError("State coverage was not reached in the checked prefix")


def tables():
    source = (BASE / "records/wiki.txt").read_text(encoding="ascii")
    assert sha256(source.encode("ascii")).hexdigest() == SNAPSHOT_SHA256
    ref = dict(line.split() for line in source.splitlines())
    assert list(map(int, ref)) == list(range(12, 21))
    for n, value in ref.items():
        decode(value, int(n))
    assert ref["20"] == (BASE.parent / "bb20/root-20.bbchallenge.txt").read_text(
        encoding="ascii").strip()
    print("Reference tables 12-20 match the stored digest. Row 20 matches root-20.")
    for n, (path, at) in TABLES.items():
        raw = (BASE / (path + ".txt")).read_text(encoding="ascii").strip()
        assert raw != ref[str(n)]
        table = decode(raw, n)
        lines = (BASE / (path + ".tm")).read_text(encoding="ascii").splitlines()
        assert lines == [f"{i} {a} {b}" for i, (a, b) in enumerate(table)]
        assert coverage(table) == at
        print(f"{n:2}  {Path(path).name:10}  all {n} states reached after {at} steps")


def main():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE. The checks use assertions.")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--tables", action="store_true",
                        help="only check the reference snapshot, formats and state coverage")
    args = parser.parse_args()
    tables()
    if args.tables:
        return
    for i, check in enumerate(CHECKS, 1):
        print(f"\n[{i}/{len(CHECKS)}] {check}", flush=True)
        subprocess.run([sys.executable, "-B", "-X", "utf8", check], cwd=BASE, check=True)
    print(f"\nAll {len(CHECKS)} bounded checks passed. General proofs are in the notes.")


if __name__ == "__main__":
    main()
