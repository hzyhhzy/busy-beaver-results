"""Direct word tests for the original BB(5,4) table."""
from verify import TM,load


def verify():
    r=load("Wiki5x4")
    t=TM(r)
    t.run(33)
    t.expect('E',-5,map(int,"00203023"),-5)
    t.run(36)
    t.expect('E',-9,map(int,"0"*8+"3023"),-9)
    used=set()
    count=0
    def go(w,v,turns=1):
        nonlocal count
        t=TM(r,'E',0,map(int,w),1)
        for _ in range(100000):
            t.step()
            if t.q=='Z':
                assert v is None
                break
            if t.q=='E' and t.i<min(t.t,default=0):
                turns-=1
                if turns==0:
                    t.expect('E',t.i,map(int,v),t.i+1)
                    break
        else:
            raise AssertionError((w,v))
        count+=1
        used.update(t.used)
    for n in range(15):
        for m in range(1,10):
            for u in ('','132','030223'):
                for a in '03':
                    go('0'*n+'2'*m+a+u,'0'+'2'*(m-1)+'0'*(n+2)+('2' if a=='0' else '3')+u)
                    go('0'*n+'3'+'2'*m+a+u,'0'*7+'3'+'2'*(m-1)+'0'*(n+2)+('2' if a=='0' else '3')+u,3)
                go('0'*n+'3'+'2'*m+'1'+u,None)
        for u in ('','132','030223'):
            go('0'*n+'30'+u,'0'*4+'2'*(n+3)+'3'+u,2)
        if n:
            go('0'*n+'33','0'*7+'3'+'2'*n+'0123',3)
    assert used==set(r)
    print('Wiki5x4 word rules',count,'transitions used',len(used))


if __name__=='__main__':
    verify()
