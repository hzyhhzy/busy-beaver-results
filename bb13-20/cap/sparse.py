"""Fixed Cap18. Three ones suffice. With at most two, every halting
time is <= an (ineffective) constant + 6 times the initial span.
All coordinates and states here use CORE18, so B is unchanged by A/F.
"""
from family import CORE18, PUBLIC18, SWAP18, check_name
from verify import Tape, matches, prove_local, next_round, certify

def sim(q,p,marks,steps,table=CORE18,region=None):
    t=Tape(q,p,machine=table)
    t.t=set(marks)
    lo=hi=p
    for _ in range(steps):
        if t.q=="Z":break
        if region:assert region[0]<=t.p<=region[1],(t.p,t.steps)
        lo=min(lo,t.p)
        hi=max(hi,t.p)
        t.step()
    return t,lo,hi


def packet():
    # Left-to-right 0010[B]0x -> 100010[B], no external access.
    for bit in (0,1):
        t,lo,hi=sim("B",4,{2,5} if bit else {2},12,region=(0,5))
        assert t.snapshot()==("B",6,{0,4})
        print("pass",bit,"steps",t.steps,"read interval",lo,hi)
    t,lo,hi=sim("B",4,{2,4},30,region=(-1,7))
    assert t.q=="Z" and t.steps==30
    print("single stop",t.steps,"read interval",lo,hi)
    t,lo,hi=sim("B",4,{2,4,6},53,region=(0,13))
    assert matches(t,0,[0,1,0,1],6)
    assert t.snapshot()==("F",9,{0,2,5,6,7,8,10})
    print("double stop",t.steps,"read interval",lo,hi)


def family():
    for m in list(range(1,41))+[68,100,1000]:
        k=12*m+41
        left=-2
        a=list(range(m+1))+[m-1,m]
        t,_,_=sim("B",2,{0,2*m,2*m+2},k)
        assert matches(t,left,a,m+5)
        s,_,_=sim("B",2,{0,2*m,2*m+2},k,PUBLIC18)
        assert s.snapshot()==(t.q.translate(SWAP18),t.p,t.t)
        assert t.p==2*m+5
    print("family tested through m=1000")


def singleton():
    # The complete ranges are recomputed from blank runs.
    exceptions={
        ("A",-1):(75,-5,"0122",5),
        ("C",-1):(72,-4,"0122",5),
        ("J",-7):(322,-12,"0101212",11),
        ("O",-3):(189,-7,"012112",9),
        ("Q",0):(73,-4,"0122",5),
        ("Q",2):(158,-3,"01212",7),
    }
    slide={("B",2):(0,2),("C",2):(19,3),("C",3):(9,4),("P",3):(11,4)}
    seen=set()
    n=0
    stops=0
    longest=0
    for q in "ABCDEFGHIJKLMNOPQR":
        blank,l,r=sim(q,0,set(),1000)
        assert blank.q=="Z"
        longest=max(blank.steps,longest)
        for p in range(-r,-l+1):
            n+=1
            k=q,p
            if k in exceptions:
                ticks,left,a,h=exceptions[k]
                t,_,_=sim(q,p,{0},ticks)
                assert matches(t,left,list(map(int,a)),h)
            elif k in slide:
                ticks,j=slide[k]
                t,_,_=sim(q,p,{0},ticks)
                assert t.q=="B" and t.p==j and max(t.t)==j-2
                assert {x for x in t.t if x>=j-4}=={j-2}
                assert j-5 not in t.t
            else:
                t,_,_=sim(q,p,{0},1000)
                assert t.q=="Z",(q,p,t.snapshot())
                stops+=1
            seen.add(k)
    assert set(exceptions)|set(slide)<=seen
    print("blank max",longest,"one mark cases",n,"direct",stops,
          "forest",len(exceptions),"slide",len(slide))


def two():
    # Two nearby 1s can still be extremely strong.
    t,_,_=sim("J",5,{0,1},699)
    a=list(map(int,"0121122345"))
    h=17
    assert matches(t,-13,a,h)
    print("two-mark fixed seed",t.steps,t.p)
    for _ in range(140):
        a,h=next_round(t,-13,a,h)
    certify(a,h)


if __name__=="__main__":
    check_name(CORE18,PUBLIC18,SWAP18)
    prove_local(False,CORE18)
    packet()
    family()
    singleton()
    two()
