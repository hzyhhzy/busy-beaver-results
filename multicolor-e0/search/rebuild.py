"""Synthesize local TM transitions and check a blank-tape launch.

This is a replay of a family of constrained searches. No transition files are
read until the optional --check comparison. Paths are synthesized with the
state/symbol identifications in verify.py. Change an identification or a path
length to try a neighboring design.
"""
from pathlib import Path
import argparse
import re
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1]))
from verify import (Column, gap46, joined, joined4, joined5, joined6, joined7, TM, bits, columns, forests, load, seed3, seed3small, seed3fast, seed4,
                    seed5, seed6, seed6d3, seed7, ternary, Ternary, tri12, tri13)

MODELS = {m.name: m for m in [*forests, *columns, gap46, joined, joined4, joined5, joined6, joined7, seed3, seed3small, seed3fast, seed4, seed5,
                               seed6, seed6d3, seed7, ternary, tri12, tri13]}

# Unconstrained boot/exit choices, then step counts in multi-cell windows.
# For example A02RC means state A reading 0 writes 2 and moves right to C.
HINTS = {
    'Join3x9': ('A56RA A75RA A84LB B63RA','3222253'),
    'Gap4x6': ('A35LA D05RD','223223'),
    'Join4x7': ('','22225'),
    'Join8x4': ('','5344243'),
    'Join5x6': ('','4422227'),
    'Join6x5': ('','22225'),
    'Join3x8': ('','22225'),
    'Seed5x5': ('', '22223'),
    'Tri12x3': ('A02LI E02RB F01RG', '2222333333223332'),
    'Tri13x3': ('E01LM I01RI M01LB', '2222333333223332'),
    'Seed11x3': ('', '2222333333223332'),
    'Forest7x4': ('F30LG G03LB', '22223'),
    'Forest8x4': ('C33LH G03LB H00LG', '22223'),
    'Long8x4': ('A03RH G01LF G31LA H30LG', '22223'),
    'Quad7x4': ('A12RA E01LB', '22223'),
    'Forest6x5': ('A02RC B32RB C01LB', '22223'),
    'Forest4x7': ('A04RD', '22225'),
    'Forest4x8': ('C07RB C40RA D02RA', '22223'),
    'Forest5x6': ('A42RD D34RD D45RA', '22223'),
    'Long3x10': ('A26RA A82LC C04RB', ''),
    'Forest3x10': ('A05LC B35RA B53LB', ''),
    'Forest4x9': ('A08LC B83RA D01RB', '22223'),
    'Forest3x9': ('', ''),
    'Carry7x4': ('', '222213'),
    'Carry8x4': ('H01LD H21LH', '222213'),
    'Seed6x4': ('', '222215'),
    'Seed3x9': ('', ''),
    'Column10x3': ('B01RZ I21LA', '22223322533'),
    'Column11x3': ('A02LD C01RZ D01LE J20LF', '223322333'),
    'Column6x4': ('A03LB A21RZ B02RB B21RF', '22223'),
    'Column5x5': ('D21LD D31RZ E44RA', '2222227'),
    'Column4x6': ('B31RZ D04RD D42RB', '22223'),
    'Column3x8': ('A01RB B54LA B61RZ', '22222255'),
    'Column3x9': ('A61RZ A72LC A80LB B06RB', '22222277'),
    'Tail3x7': ('A02RB C01RZ', '22222299'),
    'Swing3x7': ('A06RC A61RZ C05LB', '22222255'),
    'Swing3x8': ('A06RB A75LA B61RZ', '22222277'),
    'Deep10x3': ('A02LC D01RZ', '223322731'),
    'Seed8x3': ('A21RZ','22223522333'),
    'Fast9x3': ('A11RZ','223322333'),
    'Seed9x3': ('A21RZ', '225522333'),
    'Seed5x4': ('B21RZ', '2222322333'),
    'Seed4x5': ('C21RZ', '2222225'),
    'Seed3x6': ('A51RZ', '22222233'),
    'Seed4x6': ('D01RZ', '2222225'),
    'Seed3x7': ('A61RZ', '2222223'),
}


def dimensions(model):
    return tuple(map(int, re.search(r'(\d+)x(\d+)', model.name).groups()))


def tokens(table, n, m):
    rows = []
    for i in range(n):
        row = ''
        for c in range(m):
            edge = table.get((chr(65+i), c))
            if edge is None:
                row += '---'
            else:
                w, d, q = edge
                row += str(w) + ('R' if d > 0 else 'L') + q
        rows.append(row)
    return '_'.join(rows)


def launch(model, r):
    if not model.boot:
        return True
    tm = TM(r)
    k, base, *info = model.boot
    try:
        tm.run(k)
        if isinstance(model, Column):
            h, ds, tail = info
            model.check(tm, base, bits(model.d, map(int, ds)), h, model.left(base), tail)
        else:
            ds, h = info
            if isinstance(ds, int):
                ds = list(range(ds))
            if isinstance(model,Ternary):
                model.check(tm,ds,h,base)
            else:
                model.check(tm, base, ds, h, {i: v for i, v in tm.t.items() if i < base-1})
    except (AssertionError, KeyError):
        return False
    return True


def synthesize(model, free_boot=False):
    n, m = dimensions(model)
    states = [chr(65+i) for i in range(n)]
    r = {}
    work = []
    hints, lengths = HINTS[model.name]
    stream = iter(map(int, lengths))
    for word in hints.split():
        q, a, b, d, p = word
        if not free_boot or p == 'Z':
            r[q, int(a)] = int(b), (1 if d=='R' else -1), p
    for item in model.spec():
        q, ip, op, p, end, *positions = item
        start = positions[0] if positions else 0
        if len(ip) == 1:
            edge = op[0], end, p
            if r.setdefault((q, ip[0]), edge) != edge:
                return
        else:
            work.append((next(stream), q, ip, op, p, end, start))
    assert next(stream, None) is None
    work.sort()

    def predict(task):
        # Stop when the first unknown transition is needed. All shorter
        # executions are rejected, including any departure at the wrong end.
        ticks, q, ip, op, dest, end, pos = task
        buf = list(ip)
        while ticks:
            if q == 'Z' or not 0 <= pos < len(buf):
                return False
            key = q, buf[pos]
            if key not in r:
                return key, ticks, pos, buf, op, dest, end
            w, d, q = r[key]
            buf[pos] = w
            pos += d
            ticks -= 1
        return pos == end and q == dest and tuple(buf) == op

    def extensions(pending):
        remaining, first = [], None
        for task in pending:
            gap = predict(task)
            if gap is False:
                return
            if gap is not True:
                remaining.append(task)
                if first is None or gap[1] < first[1]:
                    first = gap
        if first is None:
            yield r.copy()
            return
        key, ticks, pos, buf, op, dest, end = first
        if ticks == 1:
            if abs(end-pos) != 1:
                return
            r[key] = op[pos], end-pos, dest
            yield from extensions(remaining)
            del r[key]
            return
        for step in (-1, 1):
            j = pos+step
            if not 0 <= j < len(buf) or abs(j-end) > ticks-1:
                continue
            # If the old cell cannot be visited again, its final symbol is forced.
            writes = (op[pos],) if abs(pos-end)+2 > ticks else range(m)
            for p in states:
                for w in writes:
                    r[key] = w, step, p
                    yield from extensions(remaining)
                    del r[key]

    yield from extensions(work)


def recover_boot(model, rules):
    """Try every working transition on the first missing boot edge, recursively."""
    if not model.boot:
        yield rules
        return
    n, m = dimensions(model)
    steps = model.boot[0]

    def visit():
        t = TM(rules)
        for _ in range(steps):
            if t.q == 'Z':
                return
            key = t.q, t.t.get(t.i, 0)
            if key not in rules:
                for state in range(n):
                    for delta in (-1, 1):
                        for value in range(m):
                            rules[key] = value, delta, chr(65+state)
                            yield from visit()
                del rules[key]
                return
            t.step()
        if launch(model, rules):
            yield rules.copy()

    yield from visit()


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('names', nargs='*')
    p.add_argument('--check', action='store_true', help='compare the result to the published tables')
    p.add_argument('--all', action='store_true', help='print alternative local solutions as well')
    p.add_argument('--free-boot', action='store_true',
                   help='rediscover startup edges too, slower and limited to one table')
    args = p.parse_args()
    if args.free_boot and len(args.names) != 1:
        p.error('give one model name with --free-boot')
    for name in args.names or list(MODELS):
        if name not in MODELS:
            p.error('unknown model '+name)
        model = MODELS[name]
        count = hits = 0
        seen = set()
        for rules in synthesize(model, args.free_boot):
            count += 1
            variants = recover_boot(model, rules) if args.free_boot else [rules]
            for table in variants:
                if not launch(model, table):
                    continue
                row = tokens(table, *dimensions(model))
                if row in seen:
                    continue
                seen.add(row)
                hits += 1
                if args.all or (args.names and hits == 1):
                    print(name, hits, row)
        print(name, 'local', count, 'accepted', hits)
        if args.check:
            expected = tokens(load(name), *dimensions(model))
            assert expected in seen, 'failed to reconstruct '+name
    if args.check:
        print('All selected tables were reconstructed.')


if __name__ == '__main__':
    main()
