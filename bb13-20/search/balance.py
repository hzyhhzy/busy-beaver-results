"""Forest rule with a full left sweep. q=0 ends copying on the first
attempt past width, q=1 allows O to run on until the first C.
Virtual states A=P B=Q C=R D=S E=K F=T G=reset. Mark order ocfp.abxz:
o,c are matched, f is fuel, p=00 is pending. a,b are in transit, x,z are raw.
"""
from itertools import product

def depth(word):
    out = []
    y = 0
    for j in word + "O":
        if j == "O":
            out.append(y)
            y += 1
        else:
            y -= 1
            if y < 0:
                return None
    return out

def mathstep(word, h, q=0, grow=1):
    a = depth(word)
    assert a and len(word)<h and q in (0,1)
    if a[-1]==0:
        return (word[:word.rindex("O")], h) if word else (None,h)
    i = len(a)-2
    while a[i]>=a[-1]:
        i -= 1
    k = 2*i-a[i]
    # The word cycles through parent + balanced v + final C.
    body = word[k:]+"C"
    extent = (body*(2+h//len(body)))[:h+len(body)]
    raw = word+"C"+extent
    end = h
    if q:
        while raw[end]=="O":
            end += 1
    pos = end-len(body)+1
    before = raw[:pos]
    bal = before.count("O")-before.count("C")
    w2 = raw[:end]+"C"*(1+bal)
    return w2[:w2.rindex("O")],len(w2)+grow

def macrostep(word,h,q=0,grow=1):
    t = ["x" if a=="O" else "z" for a in word]+["f"]*(h-len(word))+["p"]*(h+10)
    i, s = len(word)-1, "S"
    for _ in range(200*(h+2)**2):
        assert -1<=i<len(t)
        if i<0:
            if s=="S":
                s="G"
            elif s=="R":
                s="K"
            elif s=="T":
                return None,t.count("f")
            else:
                raise ValueError(s)
            i+=1
            continue
        v=t[i]
        if s in "PQ":
            if v in "oc":
                t[i]="a" if v=="o" else "b"
                i+=1
            else:
                if v=="f" or s=="Q" and q:
                    t[i]="o" if s=="Q" else "c"
                    s="R"
                else:
                    t[i]="c"
                    s="S"
                i-=1
        elif s=="K":
            assert v in "oc"
            t[i]="x" if v=="o" else "z"
            s="Q" if v=="o" else "P"
            i+=1
        elif s in "RS":
            if v in "ab":
                t[i]="o" if v=="a" else "c"
                i-=1
            elif s=="R":
                assert v in "xz"
                s="K"
                i+=1
            elif v=="x":
                t[i]="a"
                s="P"
                i+=1
            elif v=="z":
                t[i]="p"
                i-=1
            else:
                raise ValueError((t,i,s))
        elif s=="G":
            if v in "oc":
                t[i]="x" if v=="o" else "z"
                i+=1
            else:
                if v=="p" and grow:
                    t[i:i+grow]=["f"]*grow
                s="T"
                i-=1
        else:
            assert s=="T" and v in "xz"
            t[i]="f"
            if v=="x":
                m=t.index("p")
                assert t[i:m]==["f"]*(m-i)
                assert set(t[:i])<=set("xz") and set(t[m:])=={"p"}
                return "".join("O" if c=="x" else "C" for c in t[:i]),m
            i-=1
    raise RuntimeError("no turn")

def check(n):
    count=0
    for m in range(n+1):
        for u in product("OC",repeat=m):
            word="".join(u)
            a=depth(word)
            if not a:
                continue
            for q,grow,r in product(range(2),range(2),(1,2,3,4,6,9,15)):
                h=m+r
                w,z=mathstep(word,h,q,grow)
                actual=macrostep(word,h,q,grow)
                assert (w,z)==actual,(word,h,q,grow,w,z,actual)
                if w is not None:
                    b=depth(w)
                    assert len(w)<z and b[:len(a)-1]==a[:-1]
                    if a[-1]:
                        assert z>=h+1 and len(b)>=h//2
                    else:
                        assert z==h and len(b)==len(a)-1
                count+=1
    return count

if __name__=="__main__":
    import sys
    print("checks",check(int(sys.argv[1]) if len(sys.argv)>1 else 8))
    for d in range(4,10):
        for q in (0,1):
            w,h="O"*d,d+1
            for i in range(150):
                if w is None:
                    break
                w,h=mathstep(w,h,q)
            print(d,q,i+1,h,len(depth(w)) if w is not None else 0)
