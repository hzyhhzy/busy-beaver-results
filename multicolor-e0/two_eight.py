"""Direct finite checks on the original BB(2,8) table."""
from itertools import product

from verify import TM,load


def verify():
    r=load('Wiki2x8')
    t=TM(r)
    t.run(63)
    t.expect('A',-3,map(int,'0'+'3'*6+'26'),-3)
    used=t.used.copy()
    count=0
    def go(w,v):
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
        used.update(t.used)
        count+=1
    for n in range(10):
        for m in range(6):
            for bits in product('35',repeat=m):
                p='1'*n+''.join(bits)
                if not n%2:
                    go(p+'6','3'*(m+3*n//2+3)+('26' if n%4 else '2'))
                go(p+'7',None)
                if m:
                    go(p,'3'*(m-1)+'1'*(n+2)+'7')
                for u in ('','6501','131'):
                    go(p+'2'+u,'3'*m+'1'*(n+2)+u)
                    if m:
                        go(p+'1'+u,'3'*(m-1)+'1'*(n+2)+'5'+u)
    assert used==set(r)
    print('Wiki2x8 word rules',count,'transitions used',len(used))


if __name__=='__main__':
    verify()
