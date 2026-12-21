"""Check the pre-threshold cases used in offset.zh-CN.md."""
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / 'ordered'))
from three_blocks import build


def check():
    for n in range(3, 14):
        w = 1 << n
        rows = build(w)
        def mul(x, y):
            r = rows[x]
            return r[(y - 1) % len(r)]
        for a in (5, 6):
            x = mul(a, 2)
            assert x == mul(a+1, a+1)
            assert x == (w-8 if w > 8 else w)
            assert len(rows[a]) == (2 if w == 8 else 4)
            assert mul(a, 3) == w-8+(a+1)
            for c in range(1, a+2):
                assert mul(x, c) == w-8+c
        if w >= 16:
            assert [j for j in range(8, w, 16) if len(rows[j]) == 8] == [w-8]
            assert [mul(w-8, i) for i in range(1, 9)] == list(range(w-7, w+1))
    print('Checked pre-threshold offsets and the period-8 condition at widths 8..8192.')


if __name__ == '__main__':
    assert __debug__
    check()
