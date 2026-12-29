"""Validate finite simulations using local tape windows. Only the Python standard library is needed."""
if not __debug__:
    raise SystemExit("Please run verify.py without -O or -OO. Its checks require assertions.")

import json
from fractions import Fraction
from collections import defaultdict
import basecheck as base

R = 3
BOUND = 20

def reachable(T):
    q=["START"]; seen=set(q)
    for s in q:
        for e in T[s]:
            if e and e[2]!="HALT" and e[2] not in seen:
                seen.add(e[2]);q.append(e[2])
    return {s:T[s] for s in q}

def contexts(T):
    """Sound over-approximation of the 2R+1 bits under and around the head."""
    seen=defaultdict(set)
    seen["START"].add(0)
    q=[("START",0)]
    for s,u in q:
        e=T[s][u>>R&1]
        if not e or e[2]=="HALT":
            continue
        w,d,t=e
        u=(u&~(1<<R)) | (w<<R)
        if d==1:
            v=u>>1
            outer=1<<(2*R)
        else:
            v=(u<<1)&((1<<(2*R+1))-1)
            outer=1
        for z in (v,v|outer):
            if z not in seen[t]:
                seen[t].add(z)
                q.append((t,z))
    return seen

def local(T,s,u):
    h=0
    path=[]
    for _ in range(BOUND):
        if abs(h)>R or s=="HALT":
            break
        i=R+h
        e=T[s][u>>i&1]
        if not e:
            return path,True
        w,d,s=e
        u=(u&~(1<<i)) | (w<<i)
        h+=d
        path.append((s,h,u))
    return path,False

def rewrite(T,changes):
    G={s:list(v) for s,v in T.items()}
    for s,b,e in changes:
        assert T[s][b]
        w,d,t=e
        assert w in (0,1) and d in (-1,1) and t in T
        G[s][b]=tuple(e)
    windows=0
    ratio=Fraction(1)
    C=contexts(T)
    for s in T:
        for b in (0,1):
            if T[s][b]==G[s][b]:
                continue
            for u in C[s]:
                if u>>R&1!=b:
                    continue
                old,impossible=local(T,s,u)
                if impossible:
                    continue
                new,_=local(G,s,u)
                common=set(old).intersection(new)
                assert common,(s,b,u)
                ratio=max(ratio,min(Fraction(old.index(a)+1,new.index(a)+1) for a in common))
                windows+=1
    print(f"rewrites {len(changes)}, matching local windows {windows}, time ratio <= {ratio}")
    return reachable(G),ratio

def specialize(T):
    """Split a successor where just one bit is needed in this incoming context."""
    C=contexts(T)
    G={s:list(v) for s,v in T.items()}
    clones={}
    prefix='.'*(1+max((len(s)-len(s.lstrip('.')) for s in T),default=0))
    for s in T:
        for b,e in enumerate(T[s]):
            if not e:
                continue
            w,d,t=e
            if t=="HALT" or not all(T[t]):
                continue
            bits={u>>(R+d)&1 for u in C[s] if u>>R&1==b}
            if len(bits)!=1:
                continue
            v,=bits
            clone=prefix+t+str(v)
            assert clone not in T
            clones[clone]=t,v
            G[s][b]=w,d,clone
    for clone,(t,v) in clones.items():
        G[clone]=[G[t][b] if b==v else None for b in (0,1)]
    print("one-bit specializations",len(clones))
    return reachable(G)

def project(T):
    machine=base.read("machine.tm")
    pairs=list(base.lines("quotient.txt"))
    ids=dict(pairs)
    assert len(ids)==len(pairs)==275
    assert len(machine)==168
    assert sum(e==(1,1,"H") for row in machine.values() for e in row)==1
    assert ids["START"]=="0"
    assert set(ids)==set(T)
    assert set(ids.values())==set(machine)=={str(i) for i in range(len(machine))}
    for s in machine:
        for e in machine[s]:
            assert e and (e[2] in machine or e==(1,1,"H"))
    for s in T:
        for b,e in enumerate(T[s]):
            if not e:
                continue
            w,d,t=e
            action=(1,1,"H") if t=="HALT" else (w,d,ids[t])
            if t=="HALT":
                # Only the final write is normalized to 1 for the published table.
                assert (w,d)==(0,1)
            assert action==machine[ids[s]][b],(s,b)
    print(f"checked {len(T)} partial states -> {len(machine)} working states")
    return machine,ids

def blank(T,machine,ids):
    a=b=0
    s="START"; t="0"; u=set();v=set()
    checkpoints={}
    for i in range(500000):
        assert a==b and ids[s]==t
        if s.lstrip(".").startswith("PH") and a==min(u,default=0)+1 and u and len(u)<180:
            word="".join("1" if k in u else "0" for k in range(min(u),max(u)+1))
            runs=[len(q) for q in word.split("0")]
            if runs==[runs[0],runs[0],31,5,runs[0]]:
                assert u==v
                checkpoints.setdefault(runs[0],i)
                if runs[0]==24:break
        s,a=base.step(T,s,a,u)
        t,b=base.step(machine,t,b,v)
    assert checkpoints=={8:2313,16:23358,24:298435},checkpoints
    print("blank binary trial entrances",checkpoints)

def seed(T):
    # Rightmost unit of the second width is at 0. The tag begins at 2.
    s,h,tape="BA",8,{0}
    for _ in range(282):
        assert h>=0 and s!="IN3"
        s,h=base.step(T,s,h,tape)
    assert (s,h)==("IN3",2) and tape=={0}|set(range(2,33))
    print("31-unit tag checked with one input bit in 282 steps")

if __name__=="__main__":
    T=base.read("source.txt")
    assert len(T)==248
    base.trials()
    seed(T)
    base.arithmetic(T);base.updates(T);base.half(T);base.exits(T)
    first,second,last=json.loads((base.HERE/"edits.json").read_text(encoding="ascii"))
    assert last=="split"
    T,r1=rewrite(T,first)
    T,r2=rewrite(T,second)
    assert r1<=Fraction(3,2) and r2<=1
    assert r1*r2<=2
    print("combined old/new time ratio <=",r1*r2)
    T=specialize(T)
    M,P=project(T)
    blank(T,M,P)
