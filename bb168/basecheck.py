"""Bounded tests of the partial source controller. Run these via verify.py."""
from pathlib import Path
from itertools import product
from integer import reference, trial, width_trial, Z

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

def trials():
    count = 0
    for s in range(2, 6):
        for n, x in product(range(4), range(1, s)):
            expected = trial(s, n, x, delayed=True)
            assert width_trial(2**s, n, x) == expected, (s, n, x)
            if trial(s, n, x):
                assert expected, (s, n, x)
            count += 1
    assert not any(width_trial(w) for w in (8, 16, 24))
    print(count, "dyadic trial comparisons and three initial widths checked")

def arithmetic(T):
    f = reference(16)
    for p,q in product(range(10),range(1,11)):
        z = (-f(-p,-q))%16
        assert Z(p, q) == z
        result = trace(T,"AR",word(p,q+1,0,1),0,
                        lambda s,h,t: s in {"EN","ZE","E3","PR0","ZERO"})
        target = ("EN",z+2,word(z,0,1)) if z else ("ZE",0,"1")
        assert result[:3] == target, (p,q,z,result)
    print("100 products checked against the ordinary table")

def updates(T):
    f=reference(8)
    count=0
    for H,d,tag in product(range(2,9,2),range(1,8,2),range(3,16,2)):
        a=f(-H,-d)
        r=f(a,f(a,a)-1)
        out=(-f(r,a))%8
        h1=1+(-f(r,1-H))%8
        rb=word(H,d+1,tag,5,8)
        qr=word(h1,5,8,out+1,tag) if tag==3 else word(h1,5,8,out+1,tag-2,out+1,tag)
        result=trace(T,"PH",rb,1,lambda s,h,t:s=="SL3" and h==H+d+tag+4)
        assert result[:3]==("SL3",h1+1,qr),(H,d,tag,result,qr)
        count+=1
    print(count,"ordinary and branching cell updates checked")

def half(T):
    for X in range(2,18,2):
        result=trace(T,"HALFY",word(X,4,8,6,2),0,lambda s,h,t:s=="PH")
        if X%4==2: assert result[0]=="HALT"
        else: assert result[:3]==("PH",1,word(8,6,2,1+X//2,8)),result
    print("8 division and halt paths checked")

def exits(T):
    for W in (4,8):
        f=reference(W)
        for H,X in product(range(2,W+1,2),range(2,W+1,2)):
            y=(-f(-H,-X))%W
            r=trace(T,"PH",word(H,X+1,W,6,5,4,3),1,
                    lambda s,h,t:s=="PH" and t>H+2)
            if y==0:
                target=("PH",1,word(W+8,W+8,31,5,W+8))
                assert r[:3]==target,(W,H,X,r,target)
            elif y%4==2:
                assert r[0]=="HALT",(W,H,X,r)
            else:
                assert r[:3]==("PH",1,word(W,6,5,4,3,1+y//2,W)),(W,H,X,r)
    print("20 whole scan endings checked, including odd and failed outcomes")
