"""Check the two binary tables, the tape recoding and the BMS witness."""

from hashlib import sha256
from itertools import groupby
import json
from pathlib import Path
from random import Random
import re


HERE = Path(__file__).resolve().parent
MOVE = {"L": -1, "R": 1}


def read_table(filename, size, digest):
    data = (HERE / filename).read_bytes()
    assert sha256(data).hexdigest() == digest
    table = []
    for line in data.decode("ascii").splitlines():
        number, *entries = line.split()
        assert int(number) == len(table) and len(entries) == 2
        row = []
        for entry in entries:
            assert re.fullmatch(r"[01][LR](H|\d+)", entry)
            target = -1 if entry[2:] == "H" else int(entry[2:])
            assert -1 <= target < size
            row.append((int(entry[0]), MOVE[entry[1]], target))
        table.append(row)
    assert len(table) == size
    return table


def read_kernel():
    rules = {}
    for line in (HERE / "kernel.txt").read_text(encoding="ascii").splitlines():
        state, bit, write, direction, target = line.split()
        assert bit in ("0", "1") and write in ("0", "1")
        key = (state, int(bit))
        assert key not in rules
        rules[key] = (int(write), MOVE[direction], target)
    return rules


def check_table_image(rules, start, table, masks):
    """Follow every defined named transition and require a consistent image."""
    image = {start: 0, "halt": -1}
    names = [start]
    assert not masks.get(start) and not masks.get("halt")
    for state in names:
        before = masks.get(state, set())
        for bit in (0, 1):
            if (state, bit) not in rules:
                continue
            write, direction, target = rules[state, bit]
            # Express the next mask relative to the old position of the head.
            after = {direction + offset for offset in masks.get(target, set())}
            assert before.symmetric_difference(after) <= {0}
            out, move, dest = table[image[state]][bit ^ (0 in before)]
            assert (out, move) == (write ^ (0 in after), direction)
            if target not in image:
                assert dest >= 0
                image[target] = dest
                names.append(target)
            assert dest == image[target]
    assert {q for q, _ in rules} == set(names)
    assert set(masks) <= set(names)
    assert set(image.values()) == set(range(-1, len(table)))


def tape_for(widths):
    ones = set()
    head = 0
    for width in widths:
        ones.update(range(head, head + width))
        head += width + 1
    return ones


def tape_widths(ones):
    if not ones:
        return []
    bits = (pos in ones for pos in range(min(ones), max(ones) + 1))
    runs = [(bit, sum(1 for _ in group)) for bit, group in groupby(bits)]
    assert all(length == 1 for bit, length in runs if not bit)
    return [length for bit, length in runs if bit]


def run_to(rules, state, ones, goal, limit):
    head = 0
    for step in range(1, limit + 1):
        write, direction, state = rules[state, int(head in ones)]
        if write:
            ones.add(head)
        else:
            ones.discard(head)
        head += direction
        if state == goal:
            return head, step
    raise AssertionError(f"{goal} not reached within {limit} moves")


def check_fields(rules, cfg):
    h, width = cfg["H"], cfg["Kphysical"]
    bias, null, threshold = cfg["bias"], cfg["null"], cfg["threshold"]
    stride, margin = width - bias, threshold - bias
    assert (h, stride, margin, bias, null) == (9, 18, 10, 5, 3)
    assert h <= margin <= stride - h + 1
    ones = set()
    head, steps = run_to(rules, cfg["start"], ones, "next_field", 5000)
    assert steps == 4255 and head == min(ones) and tape_widths(ones) == [width] * h

    rng = Random(715)
    cases = [[width] * h]
    for _ in range(10):
        d = rng.randrange(4, 12)
        d += d % 2
        tail = [rng.choice([null, 7, 9, threshold+d-1-i, threshold+d-2-i])
                for i in range(rng.randrange(1, d+3))]
        cases.append([d+bias, *tail])
    for first, *tail in cases:
        d = first - bias
        old = [first, *tail]
        tail += [null] * max(0, d+1-len(tail))
        copied = [tail[i] + (d if tail[i] >= threshold+d-1-i else 0)
                  for i in range(1, d)]
        ones = tape_for(old)
        head, _ = run_to(rules, "next_field", ones, "next_field", 16_000_000)
        assert head == min(ones) and tape_widths(ones) == copied + tail
    for count in (1, 3, 8):
        ones = tape_for([null] * count)
        run_to(rules, "next_field", ones, "halt", 200)
        assert not ones


def projected_step(matrix):
    """Project one cut onto ordinary BMS parent columns, lowest row first."""
    tip = matrix[-1]
    if not tip:
        return matrix[:-1]
    row, cut = len(tip) - 1, tip[-1]
    span = len(matrix) - 1 - cut

    def lift(column):
        return tuple(p + span if p >= cut else p for p in column)

    seam = tip[:row] + matrix[cut][row:]
    core = matrix[:-1] + (seam,) + tuple(lift(col) for col in matrix[cut+1:-1])
    return core + (lift(tip[:row-1]),) if row > 1 else core


def check_cover(cfg):
    h, x = cfg["H"], cfg["x"]
    assert (x, cfg["rounds"]) == (6, 7)
    matrix = ((), (0,) * h)
    for _ in range(cfg["rounds"]):
        matrix = projected_step(matrix)
    image = cfg["witness"]
    source = [(), (0,), (1, 1), (2,) * (x+2)]
    source.extend((j-1,) for j in range(4, x+4))
    assert len(matrix) == 15 and len(image) == len(source)
    assert image[0] >= 0 and image[-1] == len(matrix) - 1
    assert all(a < b for a, b in zip(image, image[1:]))
    for col, parents in enumerate(source):
        for row, parent in enumerate(parents):
            now = image[col]
            while now > image[parent]:
                assert row < len(matrix[now])
                prev = matrix[now][row]
                assert 0 <= prev < now
                now = prev
            assert now == image[parent]


def main():
    if not __debug__:
        raise RuntimeError("Run without -O so assertions are enabled.")
    cfg = json.loads((HERE / "certificate.json").read_text(encoding="ascii"))
    rules = read_kernel()
    masks = {q: set(offsets) for q, offsets in cfg["masks"].items()}
    for filename, size, flips in [(cfg["basis"], 69, {}), (cfg["table"], 68, masks)]:
        table = read_table(filename, size, cfg["sha256"][filename])
        check_table_image(rules, cfg["start"], table, flips)
        print(f"{filename}: {size} working states, {len(rules)} named transitions checked")
    check_fields(rules, cfg)
    check_cover(cfg)
    print("Startup, field copying, null deletion and the 10-column cover verified.")


if __name__ == "__main__":
    main()
