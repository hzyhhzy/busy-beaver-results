"""Check the 66-state certificate with Python's standard library only."""

import argparse
import hashlib
import json
from pathlib import Path

HERE = Path(__file__).resolve().parent


def read_reference():
    raw = (HERE / "reference-kernel.txt").read_bytes().replace(b"\r\n", b"\n")
    assert hashlib.sha256(raw).hexdigest() == "f9cac29032427e865dc8a17283671a8c2dcd255c92de1225c1468b50c5ccbab7"
    rules = {}
    for line in raw.decode().splitlines():
        q, b, w, letter, t = line.split()
        rules[q, int(b)] = int(w), 1 if letter == "R" else -1, t
    return rules


def check66(public_json=None):
    rules = read_reference()
    if public_json:
        record = next(c for c in json.loads(Path(public_json).read_text(encoding="utf-8")) if c["name"] == "BM4-67-x7")
        reference = {q + " " + str(b): list(a) for (q, b), a in rules.items()}
        assert reference == record["gauge_proof"]["rules"]
    cfg = json.loads((HERE / "certificate-66.json").read_text())
    # On arrival at E9, the cell on the right is 1. Direct E9->E10 then
    # sees that 1. Thus E10 reading 0 has just crossed a 1 on its left.
    incoming = lambda t: {(q,b): a for (q,b),a in rules.items() if a[2] == t}
    assert incoming("E9") == {("E8",0):(1,-1,"E9")}
    assert incoming("E10") == {("E9",0):(0,1,"E10"), ("E10",1):(1,1,"E10")}
    assert cfg["start"] == "literal_3"
    assert rules["E10",0] == (0,1,"F5")
    assert rules["k_hold",1] == (1,1,"erase_atom")
    assert rules["erase_atom",0] == (0,1,"F5")
    assert cfg["edits"] == {"E10 0":[0,-1,"k_hold"]}
    rules["E10",0] = 0,-1,"k_hold"

    table = []
    for line in (HERE / "BMS-66-x7.tm").read_text().splitlines():
        number, *actions = line.split()
        assert int(number) == len(table) and len(actions) == 2
        row = []
        for action in actions:
            assert action[0] in "01" and action[1] in "LR"
            target = -1 if action[2:] == "H" else int(action[2:])
            assert -1 <= target < 66
            row.append((int(action[0]), 1 if action[1] == "R" else -1, target))
        table.append(row)
    assert len(table) == 66 and sum(t == -1 for row in table for w,d,t in row) == 1
    image = cfg["state_map"]
    assert set(image) == {q for q, _ in rules}
    assert image[cfg["start"]] == 0 and set(image.values()) == set(range(66))
    masks = {q: set() for q in set(image) | {"halt"}}
    for q, i in cfg["gauge"]:
        masks[q].add(i)
    assert not any(masks[q] for q in (cfg["start"], "next_field", "halt"))
    covered = set()
    for (q, bit), (w,d,t) in rules.items():
        assert masks[q] ^ {i+d for i in masks[t]} <= {0}
        input_bit = bit ^ (0 in masks[q])
        target = -1 if t == "halt" else image[t]
        assert table[image[q]][input_bit] == (w ^ (-d in masks[t]), d, target)
        covered.add((image[q],input_bit))
    assert len(covered) == 132
    print(f"{len(rules)} named arms, all {len(covered)} binary entries, one halt arm.")
    print("Every old move costs one new move except E10/0, which costs three.")


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("--champions-json", help="optionally compare the reference to the pinned public JSON")
    check66(ap.parse_args().champions_json)
