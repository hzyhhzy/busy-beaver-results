"""Check every binary entry of the seeded field machine; Python standard library."""
from hashlib import sha256
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent
REF = HERE.parent / "reference-kernel.txt"


def main():
    raw = REF.read_bytes().replace(b"\r\n", b"\n")
    assert sha256(raw).hexdigest() == "f9cac29032427e865dc8a17283671a8c2dcd255c92de1225c1468b50c5ccbab7"
    rules = {}
    for line in raw.decode().splitlines():
        q,b,w,d,t = line.split()
        rules[q,int(b)] = int(w), (1 if d=="R" else -1), t
    # This detour crosses a one to the left of E10/0 on every source run.
    assert rules["E10",0] == (0,1,"F5")
    assert rules["k_hold",1] == (1,1,"erase_atom")
    assert rules["erase_atom",0] == (0,1,"F5")
    rules["E10",0] = (0,-1,"k_hold")
    for entry in [("route1",1), ("template_or_data",0), ("source_or_boot",0), ("home_mode",0)]:
        del rules[entry]
    # Runtime copy completion looks for 00 followed by exterior 0.
    assert rules["N5",0] == (0,1,"N6") and rules["N5",1] == (1,1,"N5")
    assert rules["N6",0] == (0,-1,"exterior_blank") and rules["N6",1] == (1,1,"N5")
    assert rules["locate_active",0] == (0,1,"locate_active_test")
    assert rules["locate_active",1] == (1,1,"locate_active")
    assert rules["locate_active_test",0] == (0,1,"home_mode")
    assert rules["locate_active_test",1] == (1,1,"locate_active")
    assert rules["length_test",0] == (1,1,"N5")
    rules["length_test",0] = (1,1,"locate_active")
    rules["home_mode",0] = (0,-1,"back_extra")
    rules["back_extra",0] = (0,-1,"exterior_blank")
    live=["next_field"]
    for q in live:
        for b in (0,1):
            a=rules.get((q,b))
            if a and a[2]!="halt" and a[2] not in live:
                live.append(a[2])
    cfg=json.loads((HERE/"certificate.json").read_text())
    assert cfg["start"] == "next_field" and cfg["seed"] == {"width": 27, "height": 10}
    image=cfg["state_map"]
    assert set(image)==set(live) and image["next_field"]==0
    assert set(image.values())==set(range(61))
    assert [q for q in live if image[q]==0]==["next_field"]
    table=[]
    for line in (HERE/"BMS-61-seeded-x7.tm").read_text().splitlines():
        label,*arms=line.split()
        assert int(label)==len(table) and len(arms)==2
        row=[]
        for a in arms:
            assert a[0] in "01" and a[1] in "LR"
            t=-1 if a[2:]=="H" else int(a[2:])
            assert -1<=t<61
            row.append((int(a[0]), 1 if a[1]=="R" else -1, t))
        table.append(row)
    mask={q:set() for q in ["halt",*live]}
    for q,k in cfg["gauge"]: mask[q].add(k)
    assert mask["next_field"]==mask["halt"]==set()
    seen=set()
    for (q,b),(w,d,t) in rules.items():
        if q not in image:continue
        assert mask[q] ^ {k+d for k in mask[t]} <= {0}
        slot=(image[q],b^(0 in mask[q]))
        target = -1 if t == "halt" else image[t]
        assert table[slot[0]][slot[1]]==(w^(-d in mask[t]),d,target)
        seen.add(slot)
    assert len(table)==61 and len(seen)==122 and sum(a[2]<0 for r in table for a in r)==1
    assert table[0][0][2]==-1
    print("61 working states, 122 verified entries, one halt. All-zero tape halts in one move.")


if __name__=="__main__":
    main()
