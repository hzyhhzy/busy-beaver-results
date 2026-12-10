"""Diagnose the single exceptional transition in the 65-state partial construction."""
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def main():
    cfg=json.loads((HERE/"candidate.json").read_text(encoding="utf-8"))
    table=cfg["table"]
    m=cfg["state_map"]
    assert len(table)==65 and m["locate_active"]==m["tally_test"]==48
    assert m["locate_active_test"]==49 and m["N5"]==20
    assert table[48][0]==[0,1,m["locate_active_test"]]
    head=0
    ones=set()
    state=0
    for spent in range(5634):
        bit=int(head in ones)
        if spent==5293:
            assert (state,bit)==(48,0)
            write,move,state=0,1,m["N5"]
        else:
            write,move,state=table[state][bit]
        assert state>=0
        if write:ones.add(head)
        else:ones.discard(head)
        head+=move
    assert state==m["next_field"] and head==max(ones)
    expected={head-28*j-k for j in range(10) for k in range(27)}
    assert expected==ones
    print("With one override at move 5,294, the exact seed is present after 5,634 moves.")
    print("The unmodified 65-state table implements 0R49 at that shared entry. The override is 0R20.")


if __name__=="__main__":
    main()
