"""Word rules and valuation tests for the 3-state 6-color machine."""
from verify import TM, load


def verify():
    r=load('Wiki3x6')
    t=TM(r)
    t.run(45)
    t.expect('A',-5,map(int,'0333344'),-5)
    assert ('C',0) not in t.used
    used=set()
    count=0
    def go(w,v,expect_c0=False):
        nonlocal count
        t=TM(r,'A',0,map(int,w),1)
        for _ in range(40000):
            t.step()
            if t.q=='Z':
                assert v is None
                break
            if t.q=='A' and t.i<min(t.t,default=0):
                assert v is not None
                t.expect('A',t.i,map(int,v),t.i+1)
                break
        else:
            raise AssertionError(w)
        assert (('C',0) in t.used)==expect_c0
        used.update(t.used)
        count+=1
    for n in range(12):
        for m in range(1,12):
            p='1'*n+'3'*m
            for u in ('','24','55124','014'):
                go(p+'1'+u,'3'*(m-1)+'1'*(n+2)+'3'+u)
                go(p+'2'+u,'3'*m+'1'*(n+2)+u)
                go(p+'4'+u,'3'*(m-1)+'1'*(n+2)+'2'+u)
                go(p+'55'+u,'3'*(n+m+2)+'4'+u)
                go(p+'54'+u,None)
            go(p,'3'*(n+2)+'4'+'5'*(m-1),True)
            go(p+'5','3'*(n+2)+'4'+'5'*(m-1)+'4')
    assert used==set(r)
    print('Wiki3x6 word rules',count,'transitions used',len(used))


def residues():
    # Given k[0]=2**R-2, later k[i] are -2 modulo 2**(R+1).
    # The exact huge parameter is unnecessary for this modular test.
    assert 2**(2**4)==65536
    for R in range(2,402,2):
        mod=2**(R+1)
        k,a,b=2**R-2,1,0
        for i in range(R+2):
            if i:
                base=-4 if i%2 else 1
                assert (a-base)%(mod//(2**(i-1)))==2**(R+1-i)
            q,r=divmod(a,2)
            assert (r==b==1)==(i==R+1)
            if r==b==1:
                break
            h=k-3*q
            k,a,b=-2,(h-2-b)%mod,r
    print('Valuation tests 200')


if __name__=='__main__':
    verify()
    residues()
