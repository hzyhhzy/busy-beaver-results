"""Finite checks for the 7x3 recurrence and two blank-tape entry variants."""
from verify import TM, load


def rename(q, p):
    return p if q == 'A' else 'A' if q == p else q


def aligned(original, name, p, delay, shift):
    rules = load(original)
    changed = load(name)
    assert changed == {(rename(q,p), c): (w, d, rename(s,p)) for (q,c),(w,d,s) in rules.items()}
    a, b = TM(rules), TM(changed)
    b.run(delay)
    b.expect(p, shift, (), 0)
    for i in range(20001):
        if i < 100 or i % 100 == 0:
            assert b.i == a.i + shift and b.q == rename(a.q, p)
            assert b.t == {j+shift: c for j, c in a.t.items()}
        a.step()
        b.step()


def rewrites():
    r = load('Wiki7x3')
    t = TM(r)
    t.run(35)
    t.expect('B', -11, map(int, '0002'+'12'*2+'111'), -10)
    t.run(23)
    t.expect('B', -16, map(int, '000'+'2'*7+'012111'), -15)
    count = 0
    used = set()

    def check(w, target, calls=1):
        nonlocal count
        t = TM(r, 'B', 0, map(int, w), 1)
        for _ in range(50000):
            t.step()
            if t.q == 'Z':
                assert target is None
                break
            if t.q == 'B' and t.i < min(t.t, default=0):
                calls -= 1
                if calls == 0:
                    assert target is not None
                    t.expect('B', t.i, map(int, target), t.i+1)
                    break
        else:
            raise AssertionError((w, target))
        count += 1
        used.update(t.used)

    for n in range(25):
        for m in range(1,16):
            p = '0'*n+'2'*m
            for u in ('', '21200', '1112020', '0100012111'):
                check(p+'0'+u, '0'+'2'*(m-1)+'0'*(n+2)+'2'+u)
                check(p+'12'+u, '000'+'2'*(n+m+3)+'0'+u, 2)
                tail = '12'*(n//2+1)+'0'*(m+1)+'2'+u
                check(p+'11'+u, None if n%2 else '0002'+tail, 2)
            tail = '12'*((n+1)//2)+'1'*(m+2)
            check(p+'1', '0002'+tail if n%2 else None, 2)
    assert used == set(r)
    return count


def residues():
    # Derive L_3 modulo 4 from L_2. Check stability and then sample
    # full packet recurrences modulo 4 (the needed token count modulo 2).
    table = [(3*x+7)%4 for x in range(4)]
    for level in range(3,31):
        values = []
        for x in range(80):
            y = 1
            for _ in range(x+2):
                y = table[y]
            assert y == 1+x%2
            values.append(y)
        table = values[:4]
    j = 7
    for k in range(1,201):
        assert j % 2 == k % 2
        j = (j + table[3] + 3) % 4
    for n in range(2,400,4):
        k = n//2+1
        assert k%2 == 0
        for m in range(5,101):
            y = 3
            for _ in range(m+2):
                y = table[y]
            assert y == 1+m%2
            assert (k+1)%2 == 1
            if m%2 == 0:
                assert ((y+1)//2)%2 == 1
    assert (9*3**120-7)//2 > 2*10**24


if __name__ == '__main__':
    aligned('Wiki7x3', 'Start7x3', 'F', 1, -1)
    aligned('Return9x3', 'Start9x3', 'G', 2, 0)
    residues()
    print('7x3 word tests', rewrites(), 'residues and two blank-tape alignments passed.')
