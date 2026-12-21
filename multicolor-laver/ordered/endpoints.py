"""Finite consistency checks for the left-associated products in endpoints.zh-CN.md."""
from three_blocks import build
def evaluate(n):
    W = 1 << n
    rows = build(W)
    def mul(x,y):
        r=rows[(x-1)%W+1]
        return r[(y-1)%len(r)]
    def v(y):
        return (y & -y).bit_length()-1
    def F(a,s):
        return v(mul(a,1<<s))
    def product(seq):
        it=iter(seq)
        x=next(it)
        for b in it:
            x=mul(x,b)
        return x
    if n>=5:
        assert [F(*p) for p in [(1,1),(1,2),(5,1),(6,1),(4,2),(2,2)]] == [2,4,3,3,3,4]
        assert F(5,3)==F(1,4)
        assert F(6,3)==F(5,2)
    def composition(a,b):
        return (mul(a,b+1)-2)%W+1
    if n>=3:
        assert composition(1,1)%8==3
        if len(rows[5])<=8: assert mul(5,3)==composition(6,6)
        assert mul(composition(6,6),4)==mul(6,mul(6,4))
        assert v(product([6,6,6,4]))==F(6,F(6,2))==F(mul(5,3),2)
    if n>=5:
        for start in ([5],[6]*6+[5]):
            a=product(start)
            b=mul(a,3)
            assert F(a,0)==1 and F(a,1)>=3 and F(b,0)==0
            assert F(b,1)==F(a,2)
            assert v(product(start+[3,3,3]))==F(b,2)
            assert F(b,2)<=v(product(start+[3,3,2]))<=F(b,3)<=F(a,3)
        y=product([6]*6+[5,4])
        for j in range(1,9):
            y=mul(y,y)
            if j==1:assert v(y)==F(a,3)
            if j==3:assert v(y)==F(5,F(5,2))
            if j==8:
                h=4
                for _ in range(7):h=F(1,h)
                assert v(y)==h
    for k in (2,4,6):
        x=product([6]*k)
        assert x==mul(5,k)
        if n>=3:
            assert v(x)>=3 and F(x,2)==2
        z=product([6]*k+[5,4])
        assert v(z)==F(5,F(k,2))
        if k==2: assert v(z)==F(5,4)
        if k==4: assert v(z)==F(1,4)
        if n<5: assert z==W
def check():
    for n in range(1,14):evaluate(n)
if __name__=='__main__':
    check()
    print('Checked widths 2..8192.')
