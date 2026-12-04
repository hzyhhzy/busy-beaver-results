"""Verify binary transition tables, local simulations and the finite BMS witnesses.

Uses only the Python standard library. Run without -O (assertions are checks).
"""
from collections import deque
from itertools import groupby
from pathlib import Path
import json
import random
import re

HERE = Path(__file__).resolve().parent


def read_table(filename):
    rows = []
    for line in (HERE / filename).read_text(encoding="ascii").splitlines():
        number, *actions = line.split()
        assert int(number) == len(rows) and len(actions) == 2
        row = []
        for action in actions:
            assert action[0] in "01" and action[1] in "LR"
            dest = -1 if action[2:] == "H" else int(action[2:])
            row.append((int(action[0]), 1 if action[1] == "R" else -1, dest))
        rows.append(row)
    assert all(-1 <= dest < len(rows) for row in rows for _, _, dest in row)
    return rows


def source(config):
    lines = (HERE / "kernel.txt").read_text(encoding="ascii").splitlines()
    transitions = {}
    for line in [*lines, *config["change"]]:
        q, b, w, d, t = line.split()
        assert d in ("L", "R") and b in ("0", "1") and w in ("0", "1")
        transitions[q, int(b)] = int(w), 1 if d == "R" else -1, t
    for key in config["remove"]:
        q, b = key.split()
        del transitions[q, int(b)]
    return transitions


def homomorphism(rules, start, table):
    image = {start: 0, "halt": -1}
    pending = [start]
    for q in pending:
        for b in (0, 1):
            if (q, b) not in rules:
                continue
            w, d, t = rules[q, b]
            write, move, dest = table[image[q]][b]
            assert (w, d) == (write, move)
            if t not in image:
                assert dest >= 0
                image[t] = dest
                pending.append(t)
            assert image[t] == dest
    return image


def bits_of(widths):
    ones = set()
    pos = 0
    for w in widths:
        ones.update(range(pos, pos+w))
        pos += w+1
    return ones


def widths_of(ones):
    if not ones:
        return []
    runs = [(b, sum(1 for _ in g)) for b, g in
            groupby(i in ones for i in range(min(ones), max(ones)+1))]
    assert all(n == 1 for b, n in runs if not b)
    return [n for b, n in runs if b]


def run(rules, start, ones, head, goal, cap):
    q = start
    ones = ones.copy()
    for steps in range(cap+1):
        if steps and q == goal:
            return ones, head, steps
        w, d, q = rules[q, int(head in ones)]
        if w:
            ones.add(head)
        else:
            ones.discard(head)
        head += d
    raise ValueError(f"{start} did not reach {goal} within {cap} moves")


def check_power_core(rules, base, twice):
    # One exponent unit is immediately right of the stamp_gap head. The
    # final field is aligned to the old right end, even with old data next to it.
    for exponent in (1, 2):
        for neighbor in (set(), {2, 3, 4}, {3, 4, 5}):
            seed = set(range(1-exponent, 1)) | neighbor
            bits, head, _ = run(rules, 'stamp_gap', seed, -exponent, 'route1', 1_000_000)
            width = base**exponent+exponent+1
            assert bits == set(range(1-width, 1)) | neighbor and head == 2
    if twice:
        for neighbor in (set(), {2, 3, 4}, {3, 4, 5}):
            # At the tag test the old result is the bit at -2 and the
            # tag is the bit at 0. Filling their gap makes exponent 3.
            bits, head, _ = run(rules, 'tag_kind', {-2, 0} | neighbor, 1, 'route1', 1_000_000)
            width = base**3+4
            assert bits == set(range(1-width, 1)) | neighbor and head == 2
    if twice and base == 3:
        for neighbor in (set(), {2, 3, 4}, {3, 4, 5}):
            # The first exponent is 1 and the isolated mark is at zero.
            bits, head, _ = run(rules, 'stamp_gap', {-2, 0} | neighbor, -3, 'route1', 5_000_000)
            n = base+4
            width = base**n+n+1
            assert bits == set(range(1-width, 1)) | neighbor and head == 2


def projected_step(matrix, omit=0):
    if not matrix or not matrix[-1]:
        return matrix[:-1]
    tip = matrix[-1]
    row, cut = len(tip)-1, tip[-1]
    span = len(matrix)-1-cut
    def lift(column):
        return tuple(p+span if p >= cut else p for p in column)
    seam = tip[:row]+matrix[cut][row:]
    core = matrix[:-1]+(seam,)+tuple(lift(col) for col in matrix[cut+1:-1])
    append = max(0, row-omit)
    return core+((lift(tip[:append]),) if append else ())


def forest_check(config):
    h, x = config["H"], config["x"]
    if config.get("diagonal_trade"):
        # After one short cut the three columns cover Delta_(h-2,3).
        # One row-width trade sends (k,m) to (k-1,2m-2).
        assert config.get("omit") == 1
        t = (x+1).bit_length()
        assert h-2-t >= x+2 and 2+(1 << t) >= x+4
        return
    m = ((), (0,)*h)
    for _ in range(config.get("rounds", h+1)):
        m = projected_step(m, config.get("omit", 0))
    image = config["witness"]
    source_parents = [(), (0,), (1, 1), (2,)*(x+2)]
    source_parents.extend((j-1,) for j in range(4, x+4))
    assert len(image) == len(source_parents) and image[-1] == len(m)-1
    assert 0 <= image[0] and all(a < b for a, b in zip(image, image[1:]))
    for j, parents in enumerate(source_parents):
        for row, parent in enumerate(parents):
            now = image[j]
            while now > image[parent]:
                assert row < len(m[now])
                prev = m[now][row]
                assert 0 <= prev < now
                now = prev
            assert now == image[parent]


def reachable_windows(table, r):
    center, hi = 1 << r, 1 << (2*r)
    mask = 2*hi-1
    seen = [set() for _ in table]
    seen[0].add(0)
    pending = deque([(0, 0)])
    while pending:
        q, word = pending.popleft()
        w, d, dest = table[q][int(bool(word & center))]
        if dest < 0:
            continue
        changed = (word | center) if w else (word & ~center)
        if d == 1:
            base = changed >> 1
            cases = base, base | hi
        else:
            base = (changed << 1) & mask
            cases = base, base | 1
        for val in cases:
            if val not in seen[dest]:
                seen[dest].add(val)
                pending.append((dest, val))
    return seen


def local_trace(table, q, word, r, cap):
    head = r
    for step in range(1, cap+1):
        if q < 0 or head < 0 or head > 2*r:
            break
        bit = 1 << head
        w, d, q = table[q][int(bool(word & bit))]
        word = (word | bit) if w else (word & ~bit)
        head += d
        yield step, (q, word, head)


def verify_rewrite(config):
    old, new = read_table(config["source"]), read_table(config["file"])
    im = config["mapping"]
    r, cap, factor = config["radius"], config["moves"], config["max_old_steps"]
    assert im[0] == 0 and len(im) == len(old)
    def target(q):
        return -1 if q == -1 else im[q]
    seen = reachable_windows(old, r)
    for q, windows in enumerate(seen):
        if im[q] < 0:
            continue
        for word in windows:
            b = (word >> r) & 1
            w, d, dest = old[q][b]
            if (dest < 0 or im[dest] >= 0) and (w, d, target(dest)) == new[im[q]][b]:
                continue
            left = {(target(t), bits, h) for _, (t, bits, h)
                    in local_trace(old, q, word, r, min(cap, factor))
                    if t == -1 or im[t] >= 0}
            assert any(key in left for _, key in local_trace(new, im[q], word, r, cap))
    return len(new)


def verify_masks(cfg, by_file):
    old = by_file[cfg['source']]
    rules = source(old)
    masks = {q: set(bits) for q, bits in cfg['masks'].items()}
    assert not masks.get(old['start']) and not masks.get('halt')
    transformed = {}
    for (q, bit), (w, d, target) in rules.items():
        old_mask = masks.get(q,set())
        new_mask = {d+i for i in masks.get(target,set())}
        assert (old_mask ^ new_mask) <= {0}
        transformed[q, bit ^ int(0 in old_mask)] = w ^ int(0 in new_mask), d, target
    t = read_table(cfg['file'])
    homomorphism(transformed, old['start'], t)
    return len(t)


def audit_variant(cfg):
    table = read_table(cfg["file"])
    rules = source(cfg)
    homomorphism(rules, cfg["start"], table)
    h, k, s = cfg["H"], cfg["Kphysical"], cfg["S"]
    null, bias = cfg.get("null", 2), cfg.get("bias", 2)
    threshold = cfg.get("threshold", s-2)
    assert h <= threshold-bias <= k-bias-h+1
    parity = cfg.get("parity", False)
    if parity:
        offset, trim = cfg.get("margin_shift", 0), cfg.get("boot_trim", 0)
        edge = int(cfg.get("edge_stamp", False))
        assert (s+offset) % 2 == 1 and k % 2 == edge and (k-bias) % 2 == 0
        assert threshold == s+offset-2
        assert cfg.get("omit") == 1
        if cfg["printer"][0] == "product":
            _, v, steady, tally, column = cfg["printer"]
            skip = cfg.get("primer_skip", 0)
            assert (s, h, k) == (steady*v-skip+edge, tally*v-skip-2-trim, column*v-skip)
    if k <= 90:
        ones, head, _ = run(rules, cfg["start"], set(), 0, "next_field", 4_000_000)
        assert head == min(ones) and widths_of(ones) == [k]*h
    elif k <= 1500:
        for q, stamp in ((cfg.get("short_stamp", cfg["start"]), s),
                         (cfg.get("long_stamp", "init_0"), k)):
            ones, head, _ = run(rules, q, set(), 0, "route1", 3_000_000)
            assert len(ones) == stamp and max(ones)-min(ones)+1 == stamp
    if cfg.get("printer", [""])[0] == "power":
        _, u, v = cfg["printer"]
        assert s == v**u+u+1 and k == v**(u+1)+u+2
        assert h == s-(2+cfg.get("boot_trim", 0) if parity else 4)
    if cfg.get("printer", [""])[0] == "double_power":
        _, u, v = cfg["printer"]
        def stamp(j):
            n = v**j+j+3
            return v**n+n+1
        assert s == stamp(u) and k == stamp(u+1)
        assert h == s-(2+cfg.get("boot_trim", 0) if parity else 4)
        check_power_core(rules, v, True)
    rng = random.Random(715)
    cases = [] if k > 90 else [[k]*h]
    for _ in range(10 if s < 2000 else 0):
        d = rng.randrange(4, 12)
        if parity:
            d += d % 2
        tail = [rng.choice([null, 7, 9, threshold+d-1-i, threshold+d-2-i])
                for i in range(rng.randrange(1, d+3))]
        cases.append([d+bias, *tail])
    for values in cases:
        d = values[0]-bias
        tail = values[1:]+[null]*max(0, d+2-len(values))
        expected = [v+(d if v >= threshold+d-1-i else 0)
                    for i, v in enumerate(tail[:d]) if i >= cfg.get("omit", 0)]+tail
        ones, head, _ = run(rules, "next_field", bits_of(values), 0, "next_field", 16_000_000)
        assert head == min(ones) and widths_of(ones) == expected
    for count in (1, 3, 8):
        ones, _, _ = run(rules, "next_field", bits_of([null]*count), 0, "halt", 200)
        assert not ones
    forest_check(cfg)
    return len(table)


def check_label(filename, states, x):
    match = re.fullmatch(r"BMS-(\d+)-x(\d+)(?:e(\d+))?\.tm", filename)
    assert match and int(match[1]) == states
    assert int(match[2]) * 10 ** int(match[3] or 0) == x


def main():
    if not __debug__:
        raise RuntimeError("Run without -O to keep assertions enabled")
    manifest = json.loads((HERE / "certificates.json").read_text(encoding="ascii"))
    by_file = {cfg['file']: cfg for cfg in manifest['variants']}
    for cfg in manifest["variants"]:
        size = audit_variant(cfg)
        check_label(cfg["file"], size, cfg["x"])
        print(f'{cfg["file"]}: {size} states, transition and lower-bound certificates checked', flush=True)
    for cfg in manifest["rewrites"]:
        size = verify_rewrite(cfg)
        check_label(cfg["file"], size, by_file[cfg["source"]]["x"])
        print(f'{cfg["file"]}: {size} states, finite local simulation verified', flush=True)
    for cfg in manifest.get('masked', []):
        size = verify_masks(cfg, by_file)
        assert cfg["x"] == by_file[cfg["source"]]["x"]
        check_label(cfg["file"], size, cfg["x"])
        print(f'{cfg["file"]}: {size} states, step-for-step tape encoding verified', flush=True)


if __name__ == "__main__":
    main()
