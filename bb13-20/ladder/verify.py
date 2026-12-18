"""Finite certificates for ladder15. Use Python 3.9+ without -O."""
from pathlib import Path
from itertools import product

STANDARD = Path(__file__).with_name("ladder15.txt").read_text(encoding="ascii").strip()
SWAP = str.maketrans("AB", "BA")
rows = STANDARD.translate(SWAP).split("_")
rows[0], rows[1] = rows[1], rows[0]
INTERNAL = "_".join(rows)
assert INTERNAL == "1LG1LA_0LI1RC_0LD1LG_0RE1LD_0RL1RL_1RB1RF_1LH0LA_1RF0RN_1LJ1LI_0LK1RI_1RE0LK_0RN0RF_0LG0RN_0RG1RO_1RZ1RM"


def parse(raw):
    tab = {}
    for j, row in enumerate(raw.split("_")):
        assert len(row) == 6
        for i in (0,1):
            w, d, q = row[3*i:3*i+3]
            assert w in "01" and d in "LR" and q in "ABCDEFGHIJKLMNOZ"
            tab[chr(j+65),i]=(int(w),1 if d=="R" else -1,q)
    assert len(tab)==30 and sum(q=="Z" for _,_,q in tab.values())==1
    return tab

T = parse(INTERNAL)

def marks(s):
    return {i for i,w in enumerate(s) if w=="1"}

def step(tab,q,p,t):
    w,d,nxt = tab[q,int(p in t)]
    (t.add if w else t.discard)(p)
    return nxt,p+d

def boot():
    tab = parse(STANDARD)
    q,p,t="A",0,set()
    for _ in range(250):
        q,p=step(tab,q,p,t)
    assert (q,p,t)==("F",-12,{-20,-17,-16,-15,-14,-13,2}|set(range(-11,1)))
    return q,p,sorted(t)

def local(verbose=False):
    rows = [
        ("F","1",0,1,"1","F",1),
        ("D","1",0,1,"1","D",-1),
        ("A","1",0,1,"1","A",-1),
        ("I","1",0,1,"1","I",-1),
        ("F","010",0,3,"110","D",1),
        ("F","011",0,4,"101","A",0),
        ("F","00",0,2,"10","I",0),
        ("D","011",0,3,"010","F",3),
        ("A","10",1,2,"01","A",-1),
        ("I","10",1,4,"11","I",-1),
        ("A","000",2,3,"111","F",1),
        ("A","0100",3,5,"0011","M",4),
        ("I","000",2,5,"100","F",3),
        ("I","0100",3,6,"1001","N",3),
        ("M","111",0,3,"011","M",3),
        ("M","0110",3,3,"0100","A",0),
        ("N","111",0,3,"110","N",3),
        ("N","10",0,2,"11","Z",2),
        ("N","0000",0,9,"1110","I",-1),
        ("A","0"*13+"1001"+"011"*2,15,167,"100"+"1"*5+"0"+"1"*12+"01","F",8),
    ]
    for state,word,p0,cost,goal,end,p1 in rows:
        assert len(word)==len(goal)
        q,p,t = state,p0,marks(word)
        for _ in range(cost):
            assert 0<=p<len(word) and q!="Z", (state,word,q,p)
            q,p = step(T,q,p,t)
        assert (q,p,t)==(end,p1,marks(goal)), (state,word,q,p,t)
        if verbose:
            print(f"{state} {word} [{p0}] -> {q} {goal} [{p}] ({cost} steps)")
    return len(rows)

def orbit(table,seed):
    path=[]
    indices={}
    while seed not in indices:
        indices[seed]=len(path)
        path.append(seed)
        seed=table[seed]
    j=indices[seed]
    return path,j,len(path)-j

def diagonal(verbose=False):
    # Rows of G_i modulo 3^11. For i>=2 use only x>=39, x=3 (mod 4),
    # and maintain G_i(3) explicitly. The initial G_1 formula works for all x.
    P = 3**11
    ys=[4,8,39]
    path,j,period = orbit([(4*r+7)%P for r in range(P)],3)
    assert j==0 and period==P
    table=[path[(x+1)%P] for x in range(P)]
    low=table[3]
    i=2
    while i<16:
        ys.append(table[ys[-1]])
        tail,j,period = orbit(table,low)
        path = [3]+tail
        j+=1
        if verbose:
            print("G",i,"at 3",low,"start",j,"period",period,"next y",ys[-1])
        assert 1<=j<=40 and (4*P)%period==0
        low2=path[4 if 4<j else j+(4-j)%period]
        # Since P=-1 (mod 4), r + ((r-3) mod 4) P is 3 mod 4.
        table2=[path[j+(r+((r-3)%4)*P+1-j)%period] for r in range(P)]
        if table==table2 and low==low2 and ys[-1]==ys[-4]:
            break
        low,table=low2,table2
        i+=1
    assert ys==[4,8,39,60421,63380,55794,44134,8996,101757,44134]
    return ys[6:9]

def residue(verbose=False):
    tail = diagonal(verbose)
    power=3**11
    x=(tail[15%3]+31)%power
    result=[5,44,x]
    for _ in range(9):
        assert x%3==2
        n=(x+1)//3
        power//=3
        x=(tail[n%3]+2*n+1)%power
        result.append(x)
    assert power==9 and result==[5,44,44165,38441,14942,5837,674,116,230,14,5,8]
    assert (x+6)%9==5 and ((x+4)//3)%3==1
    return result

def config(outer,x,digits):
    s=("100" if outer else "")+"1"*x+"0"+"".join("1"*d+"0" for d in digits)
    p=3*outer+x
    return {j-p for j in marks(s)}

def follow(outer,x,digits,goal,cap=5000):
    t=config(outer,x,digits)
    q,p="F",0
    for c in range(1,cap+1):
        q,p=step(T,q,p,t)
        if q=="Z":
            assert isinstance(goal,int) and len(t)==goal
            return
        if q=="F" and p not in t and not isinstance(goal,int) and {i-p for i in t}==goal:
            return
    raise ValueError((outer,x,digits,q,p,goal))

def regress():
    tests=0
    for m,x,d in product(range(7),(5,8,11,17),(2,3,7)):
        tail=[d-1,3,0,2]
        start=[1]*m+[d,3,0,2]
        g=[1]*(m-1)+[x+2]+tail
        follow(0,x,start,config(0,3,g) if m else config(0,x+4,tail))
        follow(1,x,start,config(1,5,g) if m else config(0,4,[2]*((x+1)//3)+[0]+tail))
        follow(0,x,[1]*m+[0]+tail,config(1,x+2*m+1,tail))
        tests+=3
    for m in range(12):
        for x in range(5,95,3):
            n=x+2*m+2
            k,r=divmod(n,3)
            if r==2:
                goal=config(1,5,[12,1]+[2]*(k-2))
            else:
                goal=2*k+(3 if r==1 else 5)
            follow(1,x,[1]*m,goal,12000)
            tests+=1
    return tests

if __name__=="__main__":
    import sys
    if not __debug__:
        raise SystemExit("Please run without -O.")
    v="--verbose" in sys.argv
    print("250 steps",boot())
    print("local rules",local(v))
    print("outer sequence",residue(v))
    print("finite regressions",regress())
