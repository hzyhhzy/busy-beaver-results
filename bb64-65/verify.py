"""Verify the 64- and 65-state machines with only Python's standard library.
The accompanying proof explains the unbounded scans.
"""
from pathlib import Path
from hashlib import sha256
import json
import re
import time

HERE = Path(__file__).resolve().parent
DEADLINE = time.monotonic()+15


def require(ok, msg):
    if not ok:
        raise ValueError(msg)


def read_table(size,filename):
    tab = []
    for row in (HERE / filename).read_text(encoding="ascii").splitlines():
        index, *arms = row.split()
        require(index == str(len(tab)) and len(arms)==2, "row count or numbering")
        row = []
        for a in arms:
            require(re.fullmatch(r"[01][LR](H|[0-9]+)",a), "instruction")
            t = -1 if a[2:] == 'H' else int(a[2:])
            require(-1<=t<size, "state outside table")
            row.append((int(a[0]),1 if a[1]=='R' else -1,t))
        tab.append(row)
    require(len(tab)==size and sum(t<0 for row in tab for _,_,t in row)==1, "size or halts")
    return tab


def reference():
    src=(HERE.parent/"bb66"/"reference-kernel.txt").read_bytes().replace(b"\r\n",b"\n")
    require(sha256(src).hexdigest()=="f9cac29032427e865dc8a17283671a8c2dcd255c92de1225c1468b50c5ccbab7",
            "unexpected reference")
    r={}
    for line in src.decode("ascii").splitlines():
        q,b,w,d,t=line.split()
        r[q,int(b)]=(int(w),1 if d=="R" else -1,t)
    require(len(r)==153,"reference size")
    return r


def model(size,wide):
    r=reference()
    if size==64:
        del r["literal_5",0],r["literal_6",0]
        r["mul_4",0]=1,1,"mul_5"
        if wide:
            r["mul_5",0]=1,1,"mul_6"
            r["mul_6",0]=1,1,"mul_7"
            r["mul_7",0]=1,-1,"d2"
            r["literal_1",0]=0,1,"mul_6"
        else:
            r["mul_5",0]=1,-1,"d2"
        r["left_gap2",0]=0,1,"literal_3"
        r["home_mode",0]=0,-1,"literal_4"
    return r


def rewrite(src,size,wide):
    r = src.copy()
    # The last tally unit is detected via the empty left exterior.
    del r["tally_test",0],r["tally_test",1]
    r["te_eat",1]=0,1,"locate_active_test"
    r["D5",0]=0,-1,"X"
    r["X",0]=0,-1,"D6"
    r["D6",0]=1,1,"first_erase"
    r["E10",0]=int(wide),-1,"k_hold"

    # Write the temporary right-going sweep in complemented form.
    flips=[("literal_1",0),("d0",1),("d1",0),("d1",1),("mul_2",0),("mul_3",0)]
    if size==64:flips.append(("mul_4",0))
    if wide:flips.extend([("mul_5",0),("mul_6",0)])
    for key in flips:
        w,d,t=r[key]
        r[key]=1-w,d,t
    r["d2",0],r["d2",1]=r["d2",1],r["d2",0]
    # Two one-step excursions whose next read of the old cell is inverted.
    for key in ([("F2",0)] if size==65 else [])+[("new_a_or_take",1)]:
        w,d,t=r[key]
        r[key]=1-w,d,t
    for q in (["real_source","te_2"] if size==65 else [])+["seed_A","gap_1"]:
        r[q,1]=r.pop((q,0))
    # Reuse d1 for erasure. The separator is followed by 1 in the
    # copier and by a blank in the unary printer.
    if wide:
        r["length_test",1]=1,-1,"d1"
        r["k_hold",1]=1,1,"d1"
        r["mul_2",1]=1,1,"F5"
        del r["erase_atom",1],r["erase_atom",0]
    return r


def local(r,size,wide):
    def incoming(t):
        return {k for k,v in r.items() if v[2]==t}
    require(incoming("X")=={("D5",0)} and incoming("D5")=={("D4",0)},"X guard")
    require(incoming("D6")=={("X",0),("parity0",0)},"D6 guard")
    require(incoming("parity0")=={("fail_end",0),("next_T",0),("parity1",1)},"parity guard")
    require(incoming("E10")=={("E9",0),("E10",1)} and incoming("E9")=={("E8",0)},"E10 guard")
    for q,leaves in [("source_or_boot",{"real_source","te_2"}),("amount_rem",{"seed_A","gap_1"})]:
        require({r[q,b][2] for b in (0,1)}==leaves,"short excursion")
        for b in (0,1):
            w,d,t=r[q,b]
            bit=int(size==65 or q=="amount_rem")
            require(incoming(t)=={(q,b)} and (t,bit) in r and (t,1-bit) not in r,"return read")
    final="mul_7" if wide else "mul_4" if size==65 else "mul_5"
    require(incoming("d2")=={(final,0),("d2",0)}, "printer return")
    if wide:
        require(incoming("k_hold")=={("k_scan",0),("E10",0)}, "k_hold guard")
        require(incoming("d1")=={("d0",1),("d1",1),("length_test",1),("k_hold",1)}, "d1 guard")
        require(incoming("gap_1")=={("amount_rem",1)} and r["amount_rem",1]==(1,-1,"gap_1"),"field monitor")


def audit(tab,r,mp,start,wide):
    require(set(mp)==set(q for q,b in r) and set(mp.values())==set(range(len(tab))), "map")
    require(mp[start]==0 and {q for q in mp if mp[q]==mp['next_field']}==
            ({"next_field","gap_1"} if wide else {"next_field"}), "entry")
    cells=set()
    for (q,b),(w,d,t) in r.items():
        target=-1 if t=="halt" else mp[t]
        require(tab[mp[q]][b]==(w,d,target), "mismatch at "+str((q,b)))
        cells.add((mp[q],b))
    require(len(cells)==2*len(tab), "unverified slots")
    print(f"{len(r)} named transitions, {len(cells)} verified binary entries, {len(tab)} working states, one halt.")


def first_two(r,q,nf,cap,wide=False):
    tape=bytearray(4096)
    p=2048
    for step in range(1,cap+1):
        if step%16384==0:require(time.monotonic()<DEADLINE,"time budget")
        require(0<=p<len(tape),"tape cap")
        w,d,q=r[q,tape[p]]
        tape[p]=w
        p+=d
        if q==nf and (not wide or tape[p+1]==0):yield step,p,bytes(tape)


def check(size,x,height,K,delta,seed_head,boot,cut,physical_cut):
    wide=size==64 and x==6
    filename=f"BMS-{size}-x{x}.tm"
    tab=read_table(size,filename)
    ref=model(size,wide)
    cfg=json.loads((HERE/f"certificate-{size}-x{x}.json").read_text())
    mp=cfg["state_map"]
    start=cfg["start"]
    require(start==("literal_2" if size==64 else "literal_3"),"start")
    require(height<=delta<=K-height+1 and K%2==delta%2==0,"span test")
    r=rewrite(ref,size,wide)
    local(r,size,wide)
    audit(tab,r,mp,start,wide)
    phys={(i,b):a for i,row in enumerate(tab) for b,a in enumerate(row)}
    original=list(first_two(ref,start,"next_field",cut))
    current=list(first_two(phys,0,mp["next_field"],physical_cut,wide))
    require([s for s,*_ in original]==[boot,cut] and [s for s,*_ in current]==[boot+10,physical_cut],"entry times")
    for configs,pad in [(original,b""),(current,b"\1\1\1\0")]:
        s,p,t=configs[0]
        expected=pad+b"\0".join([b"\1"*(K+5)]*height)
        require(p==2048+seed_head and t==bytes(p+1-len(expected))+expected+bytes(len(t)-1-p),"wrong boot seed")
    require(current[1][1:]==original[1][1:],"after first cut")
    print(f"Blank start verified. First cut at {physical_cut} equals the full reference configuration at {cut}.")
    print("Table SHA-256 (LF):",sha256((HERE/filename).read_bytes().replace(b"\r\n",b"\n")).hexdigest())


if __name__=="__main__":
    check(64,4,7,16,10,161,2391,87939,88185)
    check(64,6,9,22,14,261,4285,219297,219723)
    check(65,7,10,22,12,290,5634,252000,252474)
