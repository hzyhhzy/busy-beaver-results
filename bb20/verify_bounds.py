"""Finite checks for bounds.zh-CN.md. Python 3.10+, integer arithmetic only."""
import verify as ref
import verify_runtime as timing

if not __debug__:
    raise RuntimeError("Please run with assertions enabled.")


X = 3458410466763512684856216037823385664724935514857730312997486937201734364727152145766529839002214
WORDS = "01234432 01234332 012332 012322 0123 01222 0122121 0121".split()
STARS = (9, 7, 4, 4, 2, 2, 1, 1, 0, 0, 0)


def checkpoint():
    ref.bbchallenge()
    total, h, a, q, i, ones = ref.after_200()
    expected = (chr(65+q), i, ones)
    old = timing.State(timing.aligned_original(), 'R', -1)
    wiki = timing.State(timing.parse(timing.WIKI))
    current = timing.State(timing.parse(timing.NEW))
    for state, time in ((old,186_445), (wiki,187_566), (current,200_014)):
        assert state.until(time).config() == expected
        assert time + 32*h + 100 < 10**6
    print("Aligned times at round 200:", old.n, wiki.n, current.n)
    trees = WORDS + ["0"+"1"*k for k in STARS]
    assert (total,h,len(a)) == (200014,178,89)
    assert "".join(map(str,a)) == "".join(trees)
    # CNF is a tuple of exponents with repetitions, zero is ().
    z = ()
    one, two, three = (z,), (z,z), (z,z,z)
    alpha = (((two,z),z),)
    beta = (((one,z,z),z),)
    want = [alpha,beta,((two,z),),((one,z,z),),((one,),),(three,),(two,one,z),(one,z)]
    assert ref.normal_values(a[:48]) == want
    assert all(u > v for u,v in zip(want,want[1:]))
    assert ref.coefficient_norm(alpha+(z,)) == ref.coefficient_norm(beta+(z,)) == 2
    assert sum(map(len,WORDS)) == 48
    print("At round 200:", total, h, len(a), "first eight CNF indices OK")
    for p,k,end in [(88,0,178),(87,0,178),(86,0,178),(84,1,180),(82,1,182),(79,2,194),(76,2,218)]:
        assert a[p:] == [0]+[1]*k
        for _ in range(1000):
            if len(a) == p:
                break
            a,h = ref.advance(a,h)
        assert len(a)==p and h==end
    assert 218-2*71 == 76
    print("Exact remaining width at prefix 76:",h)


def G3(s):
    assert 6 <= s <= 10000
    y = (1,4,4,12,12,12)[s%6]
    for _ in range(s//6):
        y = 6*((y+9)//4)
    return y


def smallstars():
    for d in range(1,4):
        for s in range(2*d,50):
            a, h = [0]+[1]*d,s
            for _ in range(100000):
                if not a:break
                a,h=ref.advance(a,h)
            assert not a
            w = [0,2*(s//2+1),6*((s+3)//4),G3(max(6,s))][d]
            assert h == w
    assert divmod(76,8)==(9,4)
    w = 6*((5+3)//4)
    assert w==12
    for i in range(3):
        w=G3(w+8)
        print("G4(76) intermediate",i+1,w)
    assert w == 35473150458361680245231510664473333535681256636912014692444813322501957327556706231356068799762698
    return w


# Enclose B*ln(n/d) using the series for 2*atanh((n-d)/(n+d)).
B = 10**145
N = 160


def series(n,d):
    assert d<=n<=2*d
    a,b=n-d,n+d
    assert 3*a<=b
    r,s=a,b
    lo=0
    for j in range(N):
        lo+= (2*B*r)//((2*j+1)*s)
        r*=a*a
        s*=b*b
    # Omitted positive tail <= 2B*(1/3)^(2N+1)/(1-1/9) < 1.
    assert 18*B < 8*3**(2*N+1)
    return lo,lo+N+1


ln2=series(2,1)
ln32=series(3,2)


def logint(n):
    k=n.bit_length()-1
    a=series(n,1<<k)
    return tuple(k*ln2[j]+a[j] for j in (0,1))


def compare(w):
    q,r=divmod(w+8,6)
    assert r==2
    z=4
    for _ in range(100):
        z=6*((z+9)//4)
    print("Rational comparison uses q =",q,"and z =",z)
    # (p+1)=(X+1)*2^(X+1), Y=G3(w+8).
    # 16(p+1)<z*(3/2)^(q-100)<=Y<(z+30)*(3/2)^(q-100)<35(p+1)/2.
    assert logint(16*(X+1))[1]+(X+1)*ln2[1] < logint(z)[0]+(q-100)*ln32[0]
    assert logint(2*(z+30))[1]+(q-100)*ln32[1] < logint(35*(X+1))[0]+(X+1)*ln2[0]
    assert 895<X<X+1<2048*(2**2048)-1
    # At argument 100 the two consecutive Hardy indices end in omega+55 and omega+56.
    assert 2*(100+55)+1 == 311 and 2*(100+56)+1 == 313
    assert 312*(2**312)-1 < X < X+1 < 314*(2**314)-1
    print("Hardy cutoff at 100: omega^2 * 7 + omega + 55")
    assert 32*(48+4)*2 < 4096
    print("Integer certificate OK. Adjacent cutoff X =",X)


if __name__=="__main__":
    checkpoint()
    compare(smallstars())
