"""Finite ordinal checks for the upper bounds in bounds.zh-CN.md."""
from verify import gap46, columns, forests, TM, bits, column_digits, tri12, tri13
from ordinals import (omega, finite, tower, norm, normal, read_pre, value,
                      digit_value, show, fs)


def iterate_g(k,alpha):
    for _ in range(k):
        alpha=omega(alpha)
    return alpha


def scale(rank):
    """Left ordinal multiplication by omega^2, in Cantor normal form."""
    return tuple(e if e and e[0] else finite(2)+e for e in rank)


def budget(time,h):
    return time+10**4*(h+10)**2


def first_rank(m):
    if m in forests or m in (tri12,tri13):
        time,base,ds,h=m.boot
        if isinstance(ds,int):
            ds=list(range(ds))
        rank=value(read_pre(ds))
    else:
        time,base,h,ds,tail=m.boot
        rank=digit_value(list(map(int,ds)))
    assert norm(rank)<=len(ds)<=h
    assert budget(time,h)<10**8
    return rank


def check_swing():
    m=next(x for x in columns if x.name=='Swing3x7')
    time,base,h,ds,tail=m.boot
    tm=TM(m.rules())
    tm.run(time)
    s=bits(m.d,map(int,ds))
    m.check(tm,base,s,h,m.left(base),tail)
    for _ in range(13):
        before=h
        s,h=m.step(tm,base,s,h,m.left(base))
        ds,j=column_digits(m.d,ds,before,m.rate,m.increment)
        assert h==j and s==bits(m.d,map(int,ds))
    assert (tm.time,h,ds)==(1545,23,'02110211021')
    assert budget(tm.time,h)<10**8
    rank=digit_value(list(map(int,ds)))
    high=omega(tower(1)+finite(2))
    small=omega(tower(1)+finite(1))
    assert rank==high*2+small+finite(3)
    assert scale(rank)==high*2+small+omega(finite(2))*3
    assert scale(rank)<high*3
    assert norm(scale(rank))<10**8
    assert 2**123>10**8
    print('Swing3x7, round 13:',tm.time,h,ds,show(scale(rank)))


def check_tail():
    m=next(x for x in columns if x.name=='Tail3x7')
    time,base,h,ds,tail=m.boot
    tm=TM(m.rules())
    tm.run(time)
    s=bits(m.d,map(int,ds))
    m.check(tm,base,s,h,m.left(base),tail)
    for i in range(131):
        before=h
        s,h=m.step(tm,base,s,h,m.left(base))
        ds,j=column_digits(m.d,ds,before,m.rate,m.increment)
        assert h==j and s==bits(m.d,map(int,ds))
        if i==128:
            assert (tm.time,h,ds)==(32876,144,'221')
        if i==129:
            assert ds=='220'*23+'22'
    assert (tm.time,h,ds)==(34810,146,'220'*23+'2121')
    big=omega(omega(finite(2)))
    rem=omega(tower(1)*2+finite(2))
    rank=digit_value(list(map(int,ds)))
    assert rank==big*23+rem+finite(23)
    assert scale(rank)==big*23+rem+omega(finite(2))*23
    assert scale(rank)<big*24
    assert norm(scale(rank))<budget(tm.time,h)<10**9
    print('Tail3x7, round 131:',tm.time,h,'strictly under 24 iterations.')


def check_chain():
    assert 2**(2**8)>20*budget(0,7)
    for k in range(1,65):
        p=k+2
        after=value(read_pre([*range(p),p-1]))
        lam=iterate_g(k,finite(2))
        assert scale(after)==after==omega(lam)
        assert norm(lam+finite(1))<=k+1
        assert lam+finite(1)<fs(tower(k+1),k+1)==iterate_g(k,finite(k+2))
        assert 2*budget(0,2*k+5)>budget(0,2*k+7)
        n=k+1
        for m in range(1,n+2):
            rank=scale(tower(m-1))
            assert rank<=omega(tower(n-1)) and norm(rank)<=budget(0,1)
        assert tower(n-1)+finite(1)<tower(n)
    print('Unary chain bounds checked.')


def main():
    W=lambda k:omega(finite(k))
    ceilings={
        'Column10x3':W(12),
        'Column11x3':omega(W(5)),
        'Column6x4':W(11)+finite(1),
        'Column5x5':W(13),
        'Column4x6':W(11),
        'Column3x8':W(3)+W(2)+finite(2),
        'Column3x9':W(22)+finite(1),
        'Swing3x8':W(12)+W(7)+finite(1),
        'Deep10x3':omega(W(2)+finite(1))+finite(1),
        'Forest6x5':tower(28),
        'Forest5x6':tower(9),
        'Forest4x7':tower(6)+finite(1),
        'Forest4x8':tower(14),
        'Forest3x10':tower(4),
        'Long3x10':iterate_g(4,iterate_g(10,tower(10)+finite(1))+finite(1)),
        'Forest4x9':iterate_g(11,tower(10)+finite(1)),
        'Carry8x4':tower(60),
        'Carry7x4':iterate_g(10,tower(11)+W(1)),
        'Forest7x4':iterate_g(6,tower(6)+finite(1)),
        'Forest8x4':iterate_g(8,tower(8)+finite(1)),
        'Tri12x3':tower(9),
        'Tri13x3':tower(11),
        'Quad7x4':iterate_g(4,tower(6)+finite(1)),
    }
    seen=set()
    for m in [*columns,*forests,tri12,tri13]:
        if not m.boot or m.name in ('Swing3x7','Tail3x7'):
            continue
        rank=first_rank(m)
        if m.name=='Join3x9':
            beta=omega(W(2))+finite(1)
            assert rank==omega(beta)*2+finite(4)
            s,h=m.run(1)
            assert s=='003310033033' and h==37
            r=scale(digit_value(list(map(int,s))))
            assert r==omega(beta)+omega(omega(W(2)))*2+W(2)*5
            assert r<omega(beta)*2 and norm(r)<10**8
            assert ceilings['Column3x9']<omega(W(2)) and norm(ceilings['Column3x9'])<10**8
            assert budget(1000*(h+10)**2+m.boot[0],h)<10**8
            print('Join3x9 comparison checked.')
            continue
        if m.name=='Forest3x9':
            leaf=W(1)
            assert rank==omega(leaf+finite(2))+finite(1)
            ds,h=m.run(2)
            late=scale(value(read_pre(ds)))
            assert ds==[0,0,1,2,1,0,1,2,0,1,2] and h==22
            assert late==omega(leaf+finite(1))+omega(leaf)*2+W(2)
            assert late<omega(leaf+finite(1))*2<omega(leaf+finite(2))<omega(W(22))
            assert m.boot[0]+2*1000*(h+10)**2+budget(0,h)<10**8
            print('Forest3x9 bound checked.')
            continue
        if m.name=='Long8x4':
            assert rank[-1]==() and len(rank)==2
            assert scale(rank)<omega(tower(37)) and norm(scale(rank))<=10**8
            assert ceilings['Forest8x4']<tower(35)<tower(37)<tower(59)
            print('Long8x4 bound checked.')
            continue
        target=ceilings[m.name]
        assert normal(rank) and normal(target)
        assert scale(rank)==omega(target),m.name
        seen.add(m.name)
    ds,H=gap46.run(4,4)
    assert (ds,H)==('2'*19,52)
    assert budget(8583,H)<10**8
    assert scale(digit_value(list(map(int,ds))))==omega(W(19))
    assert ceilings['Column4x6']<W(18)+W(3)+finite(1)<W(19)
    assert norm(ceilings['Column4x6'])<=10**8
    print('Gap4x6 comparison checked.')
    assert seen==set(ceilings)
    for old,new_lower in [('Tri12x3',tower(10)),('Quad7x4',tower(11)),('Forest7x4',tower(15)),('Forest8x4',tower(20)),('Carry7x4',tower(35)),('Forest3x10',tower(23)),('Column10x3',omega(W(2))),
                          ('Column3x8',W(12)+W(6))]:
        assert ceilings[old]<new_lower and norm(ceilings[old])<10**8
    print('Verified boot ranks',len(seen))
    check_swing()
    check_tail()
    check_chain()
    for h in (1,2,3,4,5,12,128,10**4):
        assert budget(1000*(h+10)**2,4*h+1)<20*budget(0,h)
    print('Upper-bound comparisons checked.')


if __name__=='__main__':
    main()
