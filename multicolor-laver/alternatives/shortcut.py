"""One reduction of a prepared ordered list. D2 is an exit, not a halt."""
from itertools import product
import sys

TABLE = (
    '4LB4RA1RZ3RA4RC4LA',
    '0RD------3LB1LB5LA',
    '3RC4LB2LC0LC1LC5RD',
    '3LD5RD---0RD5RD3RA',
)
T = {(chr(65+s), c): v[3*c:3*c+3]
     for s, v in enumerate(TABLE) for c in range(6)}
USED = set()


def advance(q, h, tape):
    r = q, tape.get(h, 0)
    ins = T[r]
    assert ins != '---', (q, h, tape)
    USED.add(r)
    if ins[0] == '0':
        tape.pop(h, None)
    else:
        tape[h] = int(ins[0])
    return ins[2], h+(1 if ins[1] == 'R' else -1)


def cfg(word):
    p = (word+'0').index('0')
    t = '5'*p+word[p:]+'2'
    return p, {i: int(c) for i, c in enumerate(t) if c != '0'}


def check_step(word, target):
    h, tape = cfg(word)
    W = word.count('1')+3
    q = 'D'
    if target is not None:
        end, ref = cfg(target)
    for steps in range(1, 24*(len(word)+1)**2):
        q, h = advance(q, h, tape)
        if q == 'Z':
            assert target is None
            return steps
        if target is not None and q == 'D' and tape.get(h, 0) == ref.get(end, 0):
            if len(tape) == len(ref) and all(tape.get(h+i-end) == c for i,c in ref.items()):
                return steps
    raise AssertionError((W, word, target))


def check():
    cases = [0, 0]
    for n in range(4, 14):
        for bits in product('01', repeat=n-2):
            w = '1'+''.join(bits)+'1'
            if w.count('0') < 2:
                continue
            a, b, u = w.split('0', 2)
            target = '1'+b+u if len(a) == 1 else (
                a[1:]+'0'*(3+u.count('1'))+'1'+b+u)
            check_step(w, target)
            cases[len(a) == 1] += 1
    for p in range(1, 24):
        for g in range(1, 31):
            assert check_step('1'*p+'0'+'1'*g, None) == g+4
    assert USED == {r for r, ins in T.items() if ins != '---'}
    print('Checked', *cases, 'ordinary and shortcut cases, 690 singletons,', len(USED), 'rules.')
    for w in ((8, 16) if '--long' in sys.argv else (8,)):
        word = '1'*(w-5)+'0101'
        h, tape = cfg(word)
        q = 'D'
        for n in range(100000000):
            if q == 'D' and tape.get(h) == 2:
                assert len(tape) == w-2
                assert all(tape.get(h-i) == 5 for i in range(1, w-2))
                print('Width', w, 'steps from the first mark to D2', n)
                break
            q, h = advance(q, h, tape)
        else:
            raise AssertionError(w)


if __name__ == '__main__':
    assert __debug__
    check()
