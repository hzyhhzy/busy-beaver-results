"""Finite parts of lengths.zh-CN.md. Use Python 3, with assertions enabled."""
from verify import Joined, column_digits, column_bits, bits, TM
from ordinals import omega, tower, finite, norm, fs, digit_value
from family import boost, triple, columns_needed, generate, input_spec, growth_target
from bounds import scale, iterate_g


def prefix_run(d,L,increment,n,protected):
    ds=str(d)*L
    w='1'*(L*d)
    h=len(w)
    for i in range(n):
        w,hh=column_bits(d,w,h,0,increment)
        ds,h=column_digits(d,ds,h,0,increment)
        assert hh==h and w==bits(d,map(int,ds))
        if i+1<n:
            assert ds.startswith(protected)
    return ds,h


def lower():
    for d,inc,tail in [(4,1,'04414'),(5,1,'1'),(6,1,'2'),(3,2,'1')]:
        for t in range(2,25):
            P=str(d)*(t+1)
            n=(23*d+inc-1)//inc
            assert inc*(n-1)<=23*d
            ds,h=prefix_run(d,t+2,inc,n,P)
            assert ds.startswith(P+tail)
            assert h>=d*(t+2+23)
    ds,h=prefix_run(2,4,2,100,'22')
    assert ds.startswith('22122122102212') and h==208
    assert triple(15,10**9)==85 and triple(89,10**9)>1500000
    assert boost(19,2**200000)==2**200000
    # One extra release, far beyond the printed range.
    assert columns_needed(2,2**200000,0,1)==2**200000+4
    assert growth_target(10**24000,10**24000)<2**200000
    for v in range(4,150):
        k=(v+18)//3
        assert 13*3**k//2**k-13+4>=3*(4*v+16)
        k=4*v+16
        assert 13*3**k//2**k-13>=12000*v*v
    for d in range(7,300):
        a=d.bit_length()
        assert d-a-2>=2
        z=0
        for i in range(a+2):
            z+=1+min(d,z)
        assert z>=3*d-1
    print('Lower-bound prefixes and amplification checked.')


def upper():
    W=lambda i:omega(finite(i))
    for d in range(2,21):
        for y in range(2,27):
            early=iterate_g(d-1,finite(y))
            late=iterate_g(d-2,W(y)+finite(1))
            for L,lam in ((y,early),(y+1,late)):
                ds=[d]*y+([d-1] if L>y else [])
                assert scale(digit_value(ds))==omega(lam)
                assert tower(d-1)<=lam
                assert norm(lam+finite(1))<=y
                assert lam+finite(1)<fs(tower(d),y)
            if d>=3:
                lam=late+finite(1)
                ds=[d]*y+[d-1,1]
                assert scale(digit_value(ds))==omega(lam)
                assert norm(lam+finite(1))<=y and lam+finite(1)<fs(tower(d),y)
            if d>=5:
                lam=omega(iterate_g(d-3,W(y)+finite(1))+finite(1))
                ds=[d]*y+[d-1,2]
                assert scale(digit_value(ds))==omega(lam)
                assert norm(lam+finite(1))<=y and lam+finite(1)<fs(tower(d),y)
    for d in (2,3):
        assert 20**11*10**4*(5*d+10)**2<2**(d-2)*2**256
    for d,inc,n,slack in ((2,1,4,5),(3,1,11,13),(2,2,7,14)):
        for y in range(2+(inc==2),60):
            P=str(d)*(y+1)
            mid,h=prefix_run(d,y+2,inc,n-1,P)
            assert mid==P and h==d*(y+1)+slack
            ds,h=column_digits(d,mid,h,0,inc)
            assert not ds.startswith(P)
            if (d,inc)==(2,1):
                lam=W(y)+W(2)+finite(2)
            elif d==3:
                e={2:W(2)*2+W(1)+finite(2),3:W(3)*2+finite(2)}.get(
                    y,W(y)+W(4)+finite(1))
                lam=omega(e)+finite(1)
            else:
                lam={3:W(3)*3+finite(2),4:W(4)*2+W(2)+finite(2),
                     5:W(5)*2+W(1)+finite(2),6:W(6)*2+finite(2)}.get(
                     y,W(y)+W(7)+finite(1))
            assert scale(digit_value(list(map(int,ds))))==omega(lam)
            assert tower(d-1)<=lam
            upper=lam+finite(1)
            if (d,inc,y)==(2,1,2):
                gamma=W(2)*2+W(1)
                assert fs(gamma,2)==upper
                upper=gamma
            assert norm(upper)<=y and upper<fs(tower(d),y)
    print('Shorter runs and ordinal coefficients checked.')


def start_tables():
    cases=0
    for colors in range(3,11):
        for compact in (False,True):
            for d in (2,3,4,5,8,13,32):
                model=generate(colors,d,compact)
                for t in (2,3,4,10):
                    spec,head,h=input_spec(model,t)
                    extra=int(not model.rate and (
                        d<=3 and model.increment==1 or
                        d==2 and model.increment==2 and t>=3))
                    slack=getattr(model,'slack',0)
                    assert h==d*(t+2+extra)+slack and head==h-1-slack
                    data=[v for v,count in spec for _ in range(count)]
                    tm=TM(model.rules(),model.roles[0],head,data,-len(model.pad)-d-1)
                    w='1'*(h-slack)
                    model.check(tm,0,w,h,model.left(0))
                    z,r=model.step(tm,0,w,h,model.left(0))
                    assert z==w[:-1]+('0'+'1'*slack if slack else '') and r==h+model.increment+model.rate*(len(w)-1)
                    cases+=1
    print('First physical rounds checked:',cases)


if __name__=='__main__':
    lower()
    upper()
    start_tables()
