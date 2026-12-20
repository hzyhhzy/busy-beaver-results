"""Run local rewrites for both 4-state, 5-symbol machines and compare the boots."""
from verify import TM, load


def input_word(u):
    return list(map(int, u))


def enter(rules, steps):
    t = TM(rules)
    t.run(44)
    t.expect('A', -4, input_word('142144442'), -8)
    t.run(steps-44)
    t.expect('B', -10, input_word('0223'+'2'*6+'3'), -9)
    assert ('A', 4) in t.used
    t.run(138)
    t.expect('B', -20, input_word('0'*13+'3'+'2'*6+'3'), -19)
    return t


def words(rules):
    used = set()
    count = 0

    def apply(w, v, turns=1):
        nonlocal count
        t = TM(rules, 'B', 0, input_word(w), 1)
        for _ in range(100000):
            t.step()
            assert ('A', 4) not in t.used
            if t.q == 'Z':
                assert v is None
                break
            if t.q == 'B' and t.i < min(t.t, default=0):
                turns -= 1
                if not turns:
                    assert v is not None
                    t.expect('B', t.i, input_word(v), t.i+1)
                    break
        else:
            raise AssertionError((w, v))
        used.update(t.used)
        count += 1

    for n in range(22):
        for u in ('', '10234', '0032220330', '4440'):
            p = '0'*n
            for m in range(1, 11):
                for a, b in (('0', '2'), ('3', '3')):
                    apply(p+'2'*m+a+u, '0'+'2'*(m-1)+'0'*(n+2)+b+u)
                    if n % 2:
                        apply(p+'3'+'2'*m+a+u, '0'*13+'3'+'2'*(m-1)+'0'*(n+1)+b+u, 6)
            if n % 2:
                apply(p+'30'+u, '0'+'2'*(n+3)+'3'+u)
                apply(p+'33'+u, None)
    assert used == set(rules) - {('A', 4)}
    return count


def main():
    r, s = map(load, ('Wiki4x5', 'Delay4x5'))
    assert r.keys() == s.keys() and [k for k in r if r[k] != s[k]] == [('A', 4)]
    assert r['A', 4] == (2, -1, 'C') and s['A', 4] == (4, -1, 'C')
    a, b = enter(r, 74), enter(s, 78)
    for _ in range(10000):
        assert (a.q, a.i, a.t) == (b.q, b.i, b.t) and b.time == a.time+4
        a.step()
        b.step()
    x, y = words(r), words(s)
    assert x == y
    assert (3*1+7)+3 == 13
    assert (9*3**(118+2)-7)//2 > 2*10**24
    print('4x5 boots 74 and 78, extra steps', b.time-a.time, 'word tests per table', x)


if __name__ == '__main__':
    main()
