"""Independent checks for the packed interpreter and its circular program."""
from short import *
from check import check_windows


def cases():
    for i,(m,seq) in enumerate(sorted(PROD.items())):
        g = 1+i%5
        tail = P*3+S+P+S+P*2
        yield str(m),g,g+m+1,P*m+S+tail,tail+output(seq)
    yield "halt",2,-1,P*STOP+S+P+S,"-"
    tape,h = start(4)
    m = OFFSET[ring.START]+LETTER["C"]
    v = tape[h+1:]
    assert v.startswith(P*m+S)
    yield "n4",0,m+1,v,v[2*m+2:]+output(PROD[m])
    # Edge case with a bare trailing offset, no complete symbol behind.
    m = LETTER["."]
    yield "one",1,1+m+1,P*m+S+P*OFFSET[ring.HALT],P*STOP+S
    # End-to-end run of a ring rule followed by the halt instruction.
    yield "last",0,-1,config("trim","#."),"-"


def check():
    check_windows()
    ring.check()
    k=0
    for (q,b),(_,r) in ring.RULES.items():
        for tail in (".","oc","OC#","ocOC.#"*3):
            u = "."+tail[1:] if r==ring.HALT else tail
            assert macro(q,b+u)==r
            k+=1
    print("macro checks",k)
    for n in (4,5,10,18,100):
        tape,x = start(n)
        assert tape==HEADER+R+P*77+S+(P+S)*(n+63)+P*19+S
        assert x==4385 and len(tape)==4834+4*n
        ring.check_round("o"*(n+63),n+64)
    for name,v in (("short.txt",HEADER),("short4.txt",start(4)[0]),("u15.txt",MACHINE)):
        assert (BASE/name).read_text(encoding="ascii").strip()==v
    info()


if __name__=="__main__":
    check()
    if len(argv)>1:
        with open(argv[1],"w",encoding="ascii") as f:
            print(MACHINE,HEADER,sep="\n",file=f)
            for row in cases():
                print(*row,file=f)
