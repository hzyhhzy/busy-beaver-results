"""Finite word checks for the published BB(8,3) table."""
from itertools import product

from verify import TM, load


def C(j,x,u):
    return '110'*(j+1)+'1'*x+'2'+u


def first(k,x,b,u):
    if not k and not b:
        return '2'*(x+3)+'10'+u
    if not b:
        return '2210'+'120'*(k-1)+'2'*(x+1)+'120'+u
    return '2210'+'120'*k+'2'*(b-1)+'1'*(x+1)+'2'+u


def verify():
    r=load('Wiki8x3')
    t=TM(r)
    t.run(69)
    t.expect('H',-7,map(int,'02210120212'),-7)
    t.run(41)
    t.expect('H',-14,map(int,'0'+C(0,7,'120212')),-14)
    assert ('F',0) in t.used
    used=set()
    count=0
    def go(s,target,turns=1):
        nonlocal count
        tm=TM(r,'H',0,map(int,s),1)
        for _ in range(40000):
            tm.step()
            if tm.q=='Z':
                assert target is None
                break
            if tm.q=='H' and tm.i<min(tm.t,default=0):
                turns-=1
                if turns==0 and target is not None:
                    tm.expect('H',tm.i,map(int,target),tm.i+1)
                    break
        else:
            raise AssertionError((s,target))
        used.update(tm.used)
        count+=1
    for n in range(15):
        for m in range(1,10):
            w='1'*n+'2'*m
            for u in ('','01021','120202'):
                go(w+'1'+u,'11'+'2'*(m-1)+'1'*(n+1)+'2'+u)
                if not m%2:
                    go(w+'0'+u,C(0,n+m,u))
                elif n:
                    go(w+'0'+u,None)
    for k,x,b in product(range(6),range(4,14),range(7)):
        for u in ('','1','20','01011'):
            w=C(k,x,'2'*b)
            go(w+'1'+u,first(k,x,b,u))
            go(w+'0'+u,C(k+1,x+b+1,u) if b%2 else None)
    for u in ('','0','1','212101'):
        go('2210'+u,C(0,7,u),3)
    assert used==set(r)-{('F',0)}
    assert used|t.used==set(r)
    def L3(x):
        return (9*3**(x+1)-5)//2
    assert L3(2)==119 and L3(119)>2*10**24
    print('Wiki8x3 word rules',count,'transitions used',len(used|t.used))


if __name__=='__main__':
    verify()
