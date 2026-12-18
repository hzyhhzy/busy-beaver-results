"""Independent tests at each interface. Python 3.9+, no packages."""
from collections import deque
from itertools import product
from sys import argv
from pathlib import Path
import ring
from compile15 import (MACHINE, LETTER, OFFSET, PROD, HEADER, STOP, P, S,
                       R, Z, BASE, start, output, macro, config, info)


def cases():
    for i,(m,seq) in enumerate(sorted(PROD.items())):
        gap = 2 + i%7
        # Alternating passive tokens and a final pending offset.
        tail = P*3 + S + P + S + P*2
        yield str(m),gap,gap+m+1,P*m+S+tail,tail+output(seq)
    yield "halt",3,-1,P*STOP+S+P+S,"-"
    tape, h = start(4)
    assert tape[:h+1] == HEADER+R
    m = OFFSET["scan"] + LETTER["o"]
    word = tape[h+1:]
    assert word.startswith(P*m+S)
    yield "n4",0,m+1,word,word[2*m+2:]+output(PROD[m])


def write_cases(path):
    with open(path,"w",encoding="ascii") as f:
        print(MACHINE,HEADER,sep="\n",file=f)
        for row in cases():
            print(*row,file=f)


def windows():
    # Every local path must stay inside its input interval up to the exit.
    # Rows encode state, interval, head, and the same triple on exit.
    yield "A","1",0,"A","1",1
    yield "A",P,0,"A",P,2
    yield "A","001",0,"D","010",0
    yield "D",Z,1,"D",R,-1
    yield "D",R,1,"D",R,-1
    yield "D",S,1,"D",S,-1
    yield "D",P,1,"A",S,1
    yield "A","000",0,"G","010",1
    yield "G","1",0,"G","1",-1
    yield "G",R,1,"G",R,-1
    yield "G",Z,1,"I",R,-1
    yield "I","0",0,"A","0",1
    yield "I","001",2,"L","011",1
    yield "I","101",2,"N","111",1
    yield "I",S,1,"Z",S,1
    yield "L","1",0,"L","1",1
    yield "L",P,0,"L",P,2
    yield "L","00",0,"G","10",0
    yield "N",R,0,"N",Z,2
    yield "N",S,0,"N",P,2
    yield "N","010",2,"A","100",1


def check_windows():
    rows=MACHINE.split("_")
    assert len(rows)==15 and MACHINE.count("Z")==1
    for k,(q,w,x,r,v,j) in enumerate(windows(),1):
        a=list(w)
        for _ in range(16):
            assert 0 <= x < len(w) and q != "Z",(k,w,x,q)
            i=3*int(a[x])
            a[x],d,q=rows[ord(q)-65][i:i+3]
            x+=1 if d=="R" else -1
            if (q,"".join(a),x)==(r,v,j):
                break
        else:
            raise AssertionError((k,w,x,q,a))
    print(k,"bit windows")


def check_rules():
    m = 0
    for st,b in ring.RULES:
        for tail in ("o","cOO","ocCCt.#",".."*21):
            q=deque(b+tail)
            assert macro(st,q) == ring.RULES[st,b][1]
            m+=1
    print(m,"tag rotations")


def tiny_chains():
    # This does not attempt the full n=4 calculation.
    for n in (4,5,10,18,100):
        tape,x = start(n)
        assert tape == HEADER + R + P*OFFSET["scan"] + (P+S)*(n+63) + P*LETTER["."] + S + P*LETTER["#"] + S
        assert tape[x] == "0" and x == len(HEADER)+1
        assert len(tape)-4*n == len(start(4)[0])-16
        ring.check_round("o"*(n+63),n+64)


def main():
    check_windows()
    check_rules()
    ring.check()
    tiny_chains()
    info()
    for name,expected in (("program.txt",HEADER),("input4.txt",start(4)[0]),("u15.txt",MACHINE)):
        assert (BASE/name).read_text(encoding="ascii").strip()==expected
    if len(argv)>1:
        write_cases(argv[1])


if __name__=="__main__":
    main()
