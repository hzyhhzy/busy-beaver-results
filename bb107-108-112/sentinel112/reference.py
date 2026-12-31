"""Small-table tests of the 112-state mathematical controller and its pilot."""
def table(s):
    V=1<<s
    q=[list(range(V))]+[[0]*V for _ in range(1,V)]
    for p in range(V-1,0,-1):
        for a in range(1,V):
            q[p][a]=q[q[p][a-1]][(p+1)%V]
    return q

def trial(W,q):
    V=len(q)
    P=V-W
    X=(-q[P+6][-4]%V)//2
    cells=[P+1,P+3]
    while X and not X%2:
        H=P
        for i,a in enumerate(cells):
            a=q[H][a]
            if a%4==1:
                a+=2
            r=q[a][a-2]
            cells[i]=q[r][a]
            H=(q[r][H+1]-1)%V
        X=(-q[H][-X]%V)//2
        cells.insert(-1,cells[-2])
    return bool(X)

def first_order():
    W=8
    while True:
        s=(W-1).bit_length()
        if trial(W,table(s)):
            return s
        W+=4

def check():
    for k in (2,3,4):
        s=k+3
        m=1<<s
        f=table(s)
        nu=lambda x:(x&-x).bit_length()-1 if x else s
        out=[]
        for h in (1,3,5,7):
            P=h<<k
            e=nu(f[(P+6)%m][-4])
            p=nu(f[P][1<<(e-1)])
            assert p==s
            out.append(e)
        print(k,out)
    for s in range(3,10):
        q=table(s)
        for W in range(max(8,(1<<(s-1))+4),(1<<s)+1,4):
            assert not trial(W,q)
        print(s,"checked")

if __name__=='__main__':
    check()
