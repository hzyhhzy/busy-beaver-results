"""Validate finite simulations using local tape windows. Only the Python standard library is needed."""
if not __debug__:
    raise SystemExit("Please run verify.py without -O or -OO. Its checks require assertions.")

import json
from fractions import Fraction
from collections import defaultdict
import sys
base=sys.modules[__name__]

from pathlib import Path
from itertools import product

HERE = Path(__file__).resolve().parent

def lines(path):
    for r in (HERE / path).read_text(encoding="ascii").splitlines():
        line = r.partition("#")[0].split()
        if line:
            yield line

def rule(s):
    if s == "-":
        return None
    assert s[0] in "01" and s[1] in "LR" and s[2:]
    return int(s[0]), (-1 if s[1] == "L" else 1), s[2:]

def read(path):
    T = {}
    for state, zero, one in lines(path):
        assert state not in T
        T[state] = rule(zero), rule(one)
    return T

def step(T, state, head, tape):
    e = T[state][head in tape]
    assert e, (state, head, "undefined")
    w, d, state = e
    (tape.add if w else tape.discard)(head)
    return state, head+d

def word(*runs):
    return "0".join("1"*v for v in runs)

def trace(T, state, data, start, terminal, limit=300000):
    h = start
    tape = {i for i,d in enumerate(data) if d == "1"}
    for t in range(limit):
        state,h = step(T, state, h, tape)
        if state == "HALT" or terminal(state,h,t):
            a = min(tape | {h})
            z = max(tape | {h})
            return state, h-a, "".join(str(int(i in tape)) for i in range(a,z+1)), t+1
    raise ValueError("bounded trace limit")

def reference(W):
    A = [list(range(W))] + [[0]*W for _ in range(1,W)]
    for row in range(W-1,0,-1):
        for col in range(1,W):
            A[row][col] = A[A[row][col-1]][(row+1)%W]
    return lambda a,b:A[a%W][b%W]

def arithmetic(T):
    f = reference(16)
    for p,q in product(range(10),range(1,11)):
        z = (-f(-p,-q))%16
        result = trace(T,"AR",word(p,q+1,0,1),0,
                        lambda s,h,t: s in {"EN","ZE","E3","PR0","ZERO"})
        target = ("EN",z+2,word(z,0,1)) if z else ("ZE",0,"1")
        assert result[:3] == target, (p,q,z,result)
    print("100 products checked against the ordinary table")



def entrance(T):
 for W in range(8,33,4):
    for z in range(4,2*W+1,4):
        c=base.trace(T,'PR3',word(z,W-4,W,W-2),z-2,lambda s,h,t:s=='PH')
        assert c[:3]==('PH',1,word(W+1,W,W-2,z//2+1,W)),(W,z,c)
        for p in (2,6,10,14):
            for t0 in (2,6,10,14):
                tape=word(z,4,W,6,6,p,t0)
                q=base.trace(T,'PR3',tape,z-2,lambda s,h,t:s=='PH')
                assert q[:3]==('PH',1,word(W+1,6,6,p,p,t0,z//2+1,W)),(W,z,p,t0,q)
 print("1190 terminal-preservation paths")

 for W in [4,8,16]:
    for d in range(3,W,4):
       tape=word(d,W+2,6,5,W)
       c=base.trace(T,'PR3',tape,d-2,lambda s,h,t:s=='FD',15000)
       assert c[:3]==('FD',d-2,word(d-2,0,0,0,d-2,W+2,6,5,W)),(W,d,c)
 print("7 first-row corrections")

def macro(T):
 base.arithmetic(T)
 count=0
 for W in (4,8,16):
    f=reference(W)
    for H,d in product(range(2,W+1,2),range(1,W,2)):
        a=f(-H,-d)
        if a%4!=3:continue # Reachable OLS rows have this residue.
        r=f(a,a-2)
        out=(-f(r,a))%W
        h1=1+(-f(r,1-H))%W
        rb=word(H+1,d+1,5,W,2)
        target=word(h1+1,5,W,2,out+1)
        result=base.trace(T,'PH',rb,1,lambda s,h,t:s=='PH' and h==H+d+3,1800000)
        assert result[:3]==("PH",h1+1,target),(H,d,result,target)
        count+=1
 print(count,"cell steps")
 for z in range(2,34,2):
    for d in range(1,34,4):
      result=base.trace(T,'PR3',word(z,4,8,2,d+1),z-2,lambda s,h,t:s=='PH')
      if z%4==2:assert result[0]=='HALT'
      else:assert result[:3]==('PH',1,word(9,2,2,d+1,z//2+1,8)),result
 print("144 halving paths")
 count=0
 for W in (4,8,16):
    f=reference(W)
    for H,X in product(range(2,W+1,2),range(2,W,2)):
        y=(-f(-H,-X))%W
        result=base.trace(T,'PH',word(H+1,X+1,W,6,2,6),1,lambda s,h,t:s=='PH' and t>H+2,1800000)
        if not y:expected=('PH',W-1,word(W-1,5,W+4,W+2))
        elif y%4==2:
           assert result[0]=='HALT'
           count+=1
           continue
        else:expected=('PH',1,word(W+1,6,2,2,6,1+y//2,W))
        assert result[:3]==expected,(W,H,X,result,expected)
        count+=1
 print(count,"whole scan endings")
 c=base.trace(T,'START','',0,lambda s,h,t:s=='PH')
 assert c[:3]==('PH',3,word(3,5,8,6)),c
 print("blank",c)

R = 3
BOUND = 20

def reachable(T):
    q=["START"]; seen=set(q)
    for s in q:
        for e in T[s]:
            if e and e[2]!="HALT" and e[2] not in seen:
                seen.add(e[2]);q.append(e[2])
    return {s:T[s] for s in q}

def contexts(T,R=R):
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

class UF:
    def __init__(self,n):self.p=list(range(n))
    def __call__(self,i):
        while self.p[i]!=i:
            self.p[i]=self.p[self.p[i]]
            i=self.p[i]
        return i
    def union(self,i,j):
        i=self(i); j=self(j)
        if i>j:i,j=j,i
        if i==j:return False
        self.p[j]=i
        return True
def refine(G,r):
    assert 1<=r<=12
    R=contexts(G,r)
    T={s:[e if e else (b,1,"BAD") for b,e in enumerate(v)] for s,v in G.items()}
    nodes=[(s,u) for s in T for u in sorted(R[s])]
    idx={x:i for i,x in enumerate(nodes)}
    F=UF(len(nodes))
    edges=[]
    for i,(s,u) in enumerate(nodes):
        a=u>>r&1
        w,d,t=T[s][a]
        if t in T:
            v=(u&~(1<<r))|w<<r
            if d>0:v>>=1;b=1<<(2*r)
            else:v=v<<1&((1<<(2*r+1))-1);b=1
            j=idx[t,v]
            F.union(j,idx[t,v|b])
        else:j=t
        edges.append((i,a,w,d,j))

    same=False
    while not same:
        same=True
        M={}
        for i,a,w,d,j in edges:
            if isinstance(j,int):
                key=F(i),a
                if key in M:
                    same &= not F.union(M[key],j)
                else:M[key]=j
    key={F(i):str(F(i)) for i in range(len(nodes))}
    key[F(idx['START',0])]='START'
    U={s:[(b,1,'BAD') for b in range(2)] for s in key.values()}
    for i,a,w,d,j in edges:
        x=key[F(i)]; y=key[F(j)] if type(j)==int else j
        e=(w,d,y)
        assert U[x][a][2]=='BAD' or U[x][a]==e
        U[x][a]=e
    T={s:[e if e[2]!='BAD' else None for e in v] for s,v in U.items()}
    while True:
        empty={s for s,v in T.items() if not any(v)}
        if not empty:break
        # An entrance into a state with no legal continuation would
        # contradict the source program's safety invariant.
        assert 'START' not in empty
        T={s:[e if e and e[2] not in empty else None for e in v]
           for s,v in T.items() if s not in empty}
    T=reachable(T)
    print(f"window {2*r+1} cells, {len(G)} -> {len(T)} partial states")
    return T

def project(T):
    machine=base.read("machine.tm")
    pairs=list(base.lines("quotient.txt"))
    ids=dict(pairs)
    assert len(ids)==len(pairs)==len(T)
    assert len(machine)==112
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
                assert d==1
            assert action==machine[ids[s]][b],(s,b)
    print(f"checked {len(T)} partial states -> {len(machine)} working states")
    return machine,ids

def blank(T,machine,ids):
    a=b=0
    s="START"; t="0"; u=set();v=set()
    checkpoints={}
    for i in range(500000):
        assert a==b and ids[s]==t
        if u and len(u) in [22,34,46]:
            word="".join("1" if k in u else "0" for k in range(min(u),max(u)+1))
            runs=[len(q) for q in word.split("0")]
            if runs==[runs[0],5,runs[0]+5,runs[0]+3]:
                assert u==v
                checkpoints.setdefault(runs[0]+5,i)
                if runs[0]==11:break
        s,a=base.step(T,s,a,u)
        t,b=base.step(machine,t,b,v)
    assert checkpoints and list(checkpoints)==[8,12,16],checkpoints
    print("blank binary trial entrances",checkpoints)


if __name__=="__main__":
    T=read("source.txt")
    # The three omitted source transitions are unreachable already
    # in an over-approximation by rolling windows of fifteen cells.
    reach=contexts(T,7)
    for s,b in (("DBC",1),("DB22",0),("ADx",1)):
        assert T[s][b] is None
        assert all((u>>7)&1!=b for u in reach[s])
    print("three unused transitions verified on",sum(map(len,reach.values())),"windows")
    del reach
    macro(T)
    entrance(T)
    ratio=Fraction(1)
    for item in json.loads((HERE/"edits.json").read_text(encoding="ascii")):
        if item[0]=="radius":
            T=refine(T,item[1])
        elif item=="split":
            T=specialize(T)
        else:
            T,r=rewrite(T,item)
            ratio*=r
    print("combined old/new time ratio <=",ratio)
    assert ratio<=16384
    M,P=project(T)
    blank(T,M,P)
