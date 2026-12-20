"""Check the two BB(9,3) tables against the word rules in nine.zh-CN.md."""
from itertools import product

from verify import TM, load

BASE='Wiki9x3'
NEW='Return9x3'


def E(k,x,u):
    return '10'+'110'*k+'1'*x+'2'+u


def first(k,x,b,u):
    assert k>=0 and x>=4 and b>=0
    if not k and not b:
        return '1'+'2'*(x+3)+'10'+u
    if not b:
        return '12210'+'210'*(k-1)+'2'*(x+2)+'10'+u
    return '12210'+'210'*k+'2'*(b-1)+'1'*(x+1)+'2'+u


def check_rules(name):
    r=load(name)
    tm=TM(r)
    tm.run(62)
    tm.expect('A',-8,map(int,'012211122121'),-8)
    assert ('H',0) not in tm.used
    used=tm.used.copy()
    count=0
    def go(s,target,turns=1):
        nonlocal count
        tm=TM(r,'A',0,map(int,s),1)
        k=0
        for _ in range(40000):
            if tm.q=='H' and not tm.t.get(tm.i,0):
                assert tm.t[tm.i+1]==2
                k+=1
            tm.step()
            if tm.q=='Z':
                assert target is None
                break
            if tm.q=='A' and tm.i<min(tm.t,default=0):
                turns-=1
                if turns==0 and target is not None:
                    tm.expect('A',tm.i,map(int,target),tm.i+1)
                    break
        else:
            raise AssertionError((name,s,target))
        used.update(tm.used)
        count+=1
        return tm.time,k
    trace=[]
    for n in range(15):
        for m in range(1,10):
            w='1'*n+'2'*m
            for u in ('','01021','120202'):
                trace.append(go(w+'1'+u,'1'+'2'*(m-1)+'1'*(n+2)+'2'+u))
                if not m%2:
                    trace.append(go(w+'0'+u,E(0,n+m+1,u)))
                elif not n%2:
                    trace.append(go(w+'0'+u,'122'+'02'*(n//2)+'1'*m+'2'+u))
    for k,x,b in product(range(6),range(4,14),range(7)):
        for u in ('','1','20','01011'):
            w=E(k,x,'2'*b)
            trace.append(go(w+'1'+u,first(k,x,b,u)))
            if b%2:
                trace.append(go(w+'0'+u,E(k+1,x+b+1,u)))
            elif x%2:
                t='10'+'110'*k+'1111'+'02'*(x//2)+'1'*(b+1)+'2'+u
                trace.append(go(w+'0'+u,t))
                trace.append(go(t,None))
    for u in ('','0','1','212101'):
        trace.append(go('12210'+u,E(0,13,u),5))
    assert used==set(r)
    print(name,'word rules',count,'transitions used',len(used))
    return trace


def starting_numbers():
    # The initial word is 1 22 111 22 1 2 1.
    a=1
    for _ in range(3):
        a=3*a+7
    assert a==118
    def L3(n):
        return (9*3**(n+2)-7)//2
    assert L3(1)>=100 and L3(100)>2*10**24+4
    assert L3(0)==37 and L3(1)==3*L3(0)+7
    print('Initial finite rank',a)


def verify():
    a,b=load(BASE),load(NEW)
    assert {k for k in a if a[k]!=b[k]}=={('H',0)}
    assert a['H',0]==(1,-1,'A')
    assert b['H',0]==(0,1,'D')
    assert {k for k,v in a.items() if v[-1]=='H'}=={('H',1),('G',1),('B',1)}
    assert a['H',1]==(2,-1,'H') and a['G',1]==(1,-1,'H')
    assert a['B',1]==(2,-1,'H')
    assert b['D',2]==(2,-1,'D') and b['D',0]==(1,-1,'A')
    starting_numbers()
    old=check_rules(BASE)
    new=check_rules(NEW)
    assert len(new)==len(old)
    for (t,n),(u,m) in zip(old,new):
        assert n==m and u==t+2*n
    print('H0 extra steps checked',sum(n for _,n in old)*2)


if __name__=='__main__':
    verify()
