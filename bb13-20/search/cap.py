"""Parent copy with one extra close immediately before the separator.
Start S just left of this close. Right mover P/Q toggles on each letter.
The rightmost leaf is implicit. Time = the index of the rightmost Y
(or the separator when no Y remains)."""
from itertools import product
from balance import depth

def rule(w,h):
    a=depth(w)
    assert a and h>len(w)
    if not a[-1]:
        return (w[:w.rindex("O")],h) if w else (None,h)
    i=len(a)-2
    while a[i]>=a[-1]:
        i-=1
    k=2*i-a[i]
    period=w[k:]+"C"
    q=w+"C"+period*(3+h//len(period))
    j=q.index("C",h+1)
    # The fuel ends just before j, while j is still available for separator.
    return q[:q.rindex("O",0,j)], j

def run(w,h):
    tape=["X"]+list(w)+["c","0"]+["Y"]*(h-len(w)-1)+["0"]*(2*h+10)
    s="S"
    i=len(w)
    for _ in range(500*(h+3)**2):
        assert i>=0
        r=tape[i]
        if s=="S":
            if r=="X":
                if tape[i+1]=="c":
                    return None,h
                s="Q";i+=1
            elif r in "CZ":
                tape[i]="Y";i-=1
            else:
                assert r=="O"
                tape[i]="X";s="P";i+=1
        elif s in "PQ":
            if r in "oc":
                tape[i]=r.upper()
                i+=1;s="P" if s=="Q" else "Q"
            else:
                assert r in "Y0"
                if s=="Q":
                    tape[i]="o";s="R"
                elif r=="Y":
                    tape[i]="c";s="B"
                else:
                    tape[i]="Y";s="T"
                i-=1
        elif s in "BR":
            if r in "OC":
                tape[i]=r.lower();i-=1
            elif s=="B" and r=="X":
                tape[i]="o";s="S";i-=1
            else:
                assert r in "XZ"
                tape[i]="C" if s=="B" else "O";s="K";i+=1
        elif s=="K":
            assert r in "oc"
            tape[i]="Z"
            s="P" if r=="o" else "Q";i+=1
        else:
            assert s=="T"
            if r=="C":
                tape[i]="Y";i-=1
            else:
                assert r=="O" and tape[i+1]=="Y"
                tape[i:i+2]=["c","0"]
                return "".join(tape[1:i]).replace("Z","C"),i+tape[i+2:].count("Y")
    raise ValueError(w,h,s,tape)

def check(n):
  cnt=0
  for j in range(n+1):
    for a in product("OC",repeat=j):
        w="".join(a)
        if depth(w) is None:continue
        for gap in range(1,n+5):
            h=len(w)+gap
            out=run(w,h)
            assert out==rule(w,h),(w,h,out,rule(w,h))
            if out[0] is not None:
                d=depth(out[0])
                assert d and d[:len(depth(w))-1]==depth(w)[:-1] and out[1]>len(out[0])
                if depth(w)[-1]:
                    assert out[1]>h and len(d)>=h//2
            cnt+=1
  print("checked",cnt)

if __name__=="__main__":
  import sys
  check(int(sys.argv[1]) if len(sys.argv)>1 else 9)
