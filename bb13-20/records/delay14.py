"""Direct two-machine time comparison with the BB(14) row of Champions."""
from pathlib import Path

from columns import parse, step, marks

HERE = Path(__file__).resolve().parent


def local(t, q, tape, head, steps, target):
    cells = marks(tape)
    for _ in range(steps):
        assert 0 <= head < len(tape)
        q,head=step(t,q,head,cells)
    r,x,string=target
    assert (q,head,cells)==(r,x,marks(string))


def check(total=1_000_000):
    rows = dict(line.split() for line in (HERE/'wiki.txt').read_text().splitlines())
    v = (HERE/'delay14.txt').read_text().strip()
    a, b = parse(rows['14']),parse(v)
    assert len(a)==len(b)==28
    assert {key for key in a if a[key]!=b[key]}=={('F',1),('I',1)}
    for i,t in enumerate((a,b)):
        assert {k:t[k] for k in t if t[k][2]=='F'}==(
            {('E',0):(1,-1,'F'),('I',1):(1,-1,'F')} if i==0 else
            {('E',0):(1,-1,'F')})
        if i==0:
            assert {k:t[k] for k in t if t[k][2]=='I'}=={('H',1):(1,1,'I')}
        local(t,"I","11",1,2,("E",-1,"01"))
        local(t,"E","10",1,2+2*i,("E",-1,"01"))
        local(t,"E","00",1,2,("G",1,"11"))

    # Read the first recursive entry directly. The following bounded
    # identities prove the recursive engine, independently of the suffix.
    q,p,tape="A",0,set()
    for _ in range(322):
        q,p=step(a,q,p,tape)
    assert (q,p,tape)==("E",-16,marks("10"*4+"110"+"10101000111101010111",-23))
    for q,w,x,s,end in [
        ("E","10",1,2,("E",-1,"01")),
        ("E","00",1,2,("G",1,"11")),
        ("E","1",0,1,("E",-1,"1")),
        ("G","1",0,1,("G",1,"1")),
        ("G","011",0,5,("E",-1,"101")),
        ("G","010",0,3,("J",1,"110")),
        ("J","1",0,1,("J",-1,"1")),
        ("J","011",0,3,("G",3,"010"))]:
        local(a,q,w,x,s,end)
    W2=lambda x:(3**(x+3)-5)//2
    assert W2(2)==119 and W2(119)>3*10**57 and 3**3>10

    # Compare at every shared boundary in a nontrivial blank prefix.
    p=qpos=0
    q=r="A"
    left=set()
    right=set()
    old=new=0
    hits=[]
    while old<total:
        if q=="E" and p not in left:
            bonus=2*int(p-1 in left)
            if bonus:
                hits.append(old+1)
            length=2
        elif q=="I" and p in left:
            assert p-1 in left
            length,bonus=2,0
        else:
            assert q!="F"
            length,bonus=1,0
        for _ in range(length):
            q,p=step(a,q,p,left)
            old+=1
        for _ in range(length+bonus):
            r,qpos=step(b,r,qpos,right)
            new+=1
        assert q==r and p==qpos
        if bonus or old>=total:
            assert left==right
    assert new==old+len(hits)*2
    if total==1_000_000:
        assert (old,new,len(hits),hits[0])==(total,total+42,21,147)
    print("Delay14 prefix", old, new, len(hits), "first extra pair at", hits[0])


if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    check()
