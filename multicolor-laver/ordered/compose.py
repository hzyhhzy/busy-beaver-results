"""Check the two additional four-state programs in compose.zh-CN.md."""
from itertools import product

from bridge import raw
from verify import HERE, read, run, tape

# Root, implicit units, right ends, B entry times and A entry times.
CASES = {
    9: ([6, 6, 5, 4], 2, ['4', '46'], [3, 2], [4, 4]),
    10: ([5, 4], 3, ['4', '48', '49', '406', '486', '496'],
         [3, 3, 7, 3, 3, 20], [10, 14, 14, 10, 14, 14]),
}


def validate(path, direct=False):
    rules, spec = read(path)
    k = spec['symbols']
    root, depth, flags, advance, reset = CASES[k]
    assert (spec['states'], spec['root'], spec['implicit'], spec['flags']) == (4, root, depth, flags)
    assert spec['roles'] == dict(A=1, D=2, P=3, R=4)
    assert spec['inks'] == dict(Y=6, x=7, e1=8, d=3, T=5, H=4)
    A, B, C, D = range(1, 5)
    used = set()

    def word(W, items, i):
        return [6] + raw(W, items, depth) + list(map(int, flags[i]))

    if direct:
        goals = [''.join(map(str, word(w, root, 0))) for w in (8, 16, 32)]
        print(path.name, (path/'machine.txt').read_text().strip(), -A, 3, *goals)
        return

    def check(state, seq, index, steps, final, head, out, pos=0, local=False):
        for j, s, h, m in run(rules, state, seq, steps, index):
            if j < steps:
                if local:
                    assert 0 <= h < max(len(seq), len(out)) + (0 if head > 0 and final else 6)
                used.add((s, m.get(h, 0)))
        assert (j, s, h) == (steps, final, head), (path, seq, j, s, h, steps, final, head)
        if out is not None:
            assert m == tape(out, pos), (seq, m, tape(out, pos))

    def window(s, h, src, dt, stop, end, dst):
        check(s, list(map(int, src)), h, dt, stop, end, list(map(int, dst)), local=True)

    window(A, 1, '62', 3, A, 2, '06')
    window(A, 1, '72', 3, B, 2, '83')
    window(C, 1, '72', 3, D, 2, '88')
    window(B, 1, '83', 2, A, -1, '72' if k == 9 else '65')
    for i, f in enumerate(flags):
        if i+1 < len(flags):
            window(B, 0, f, advance[i], B, -1, flags[i+1])
        else:
            window(B, 0, f, advance[i], 0, 2, '51' if k == 9 else '01214214')
        window(A, 3, '777'+f, reset[i], B, -1, '111'+(f if k == 9 else '4214'))
        if k == 9:
            window(C, 3, '777'+f, 10, B, -1, '112435')
    if k == 9:
        window(A, 2, '772435', 35, A, -1, '323232334')
        window(C, 1, '7323232334', 20, B, -1, '1221212114')
    else:
        window(C, 2, '774214', 5, B, -1, '121214')
    assert rules[B, 2] == ((7, 1, D) if k == 9 else (3, -1, A))
    assert rules[C, 7 if k == 9 else 6] == (8, 1, D)
    if k == 10:
        assert rules[D, 5] == (2, -1, A)
    for s, ch, out, step, dest in (
        (A, 1, 7, 1, A), (B, 1, 7, 1, B), (A, 7, 3, -1, A),
        (A, 8, 2, -1, A), (A, 3, 2, -1, A), (A, 0, 7, 1, C),
        (A, 6, 7, 1, C), (C, 3, 7, 1, C), (C, 1, 3, -1, A),
        (D, 1, 3, -1, A), (D, 2, 8, 1, D), (D, 3, 7, 1, D),
        (D, 4, 4, -1, B), (B, 7, 1, -1, B), (B, 8, 2, -1, B),
        (B, 0, 6, 1, A)
    ):
        assert rules[s, ch] == (out, step, dest)

    def test(W, items, i):
        scale = 2*W + 7 - 2*depth
        src = word(W, items, i)
        if not items:
            dt = (2*W*W + 5*W + 39 if k == 9 else 2*W*W - 3*W + 11) + reset[i]-reset[0]
            shift, out = 1-W, word(2*W, root, 0)
        elif items[0] == W:
            dt, shift, out = 3, 1, word(W, items[1:], i)
        elif len(items) > 1:
            a, b, *rest = items
            dt = (b-1)*scale + 1 + 2*sum(x+1-depth for x in rest)
            shift, out = 2-b, word(W, [a+1]*b+rest, i)
        elif i+1 < len(flags):
            a = items[0]
            dt = a*scale - 1 + advance[i]-3
            shift, out = 1-a, word(W, [a]*a, i+1)
        else:
            dt = W+3-depth+advance[i]
            check(A, src, 1, dt, 0, W+4-depth, None)
            return
        check(A, src, 1, dt, A, shift+1, out, shift)

    for i in range(len(flags)):
        for w in range(8, 65):
            test(w, [], i)
            for a in range(4, min(w, 18)+1):
                test(w, [a], i)
                test(w, [a, 4], i)
        for length in range(4, 11):
            for bits in product([1, 2], repeat=length):
                marks = [4+bits[j:].count(1) for j, v in enumerate(bits) if v == 2]
                test(4+bits.count(1), marks, i)

    trials = spec['blank_trials']
    assert [w for w, j, h in trials] == [8, 16, 32]
    for w, j, h in trials[:2]:
        check(A, [], 0, j, A, h+1, word(w, root, 0), h)
    assert used == set(rules), set(rules)-used
    print(path.name, 'flags', len(flags), 'rules', len(rules), 'blank', trials)


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run without -O')
    for folder in sorted(HERE.glob('compose-*/')):
        validate(folder)
