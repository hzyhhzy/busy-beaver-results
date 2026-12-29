"""Two descriptions of one finite trial. Only small widths are practical.

trial(s, n, x) uses BLTY at mark n and input x. If delayed=True it
computes a trial for D_n(x). In either case, the answer is the least
order s > x where that trial returns True.

width_trial(W, n, x) uses the integer runs of the Turing machine.
On blank tape the machine tries W = 8, 16, 24, ... with n=14, x=2.
The module performs no search or simulation at import or startup.
"""

from functools import lru_cache


def reference(width):
    """Ordinary Laver table at dyadic width, indexed modulo width."""
    if width < 2 or width & (width - 1):
        raise ValueError("width must be a power of two greater than one")
    table = [list(range(width))] + [[0] * width for _ in range(1, width)]
    for a in range(width - 1, 0, -1):
        for b in range(1, width):
            table[a][b] = table[table[a][b - 1]][(a + 1) % width]
    return lambda a, b: table[a % width][b % width]


def marks(e):
    return (e - 1, e) if e else (0,)


def trial(s, n, x, delayed=False):
    """The direct rule. A round splits before reading, except for the delay."""
    if not (s > x >= 1 and n >= 0):
        raise ValueError("require s > x >= 1 and n >= 0")
    f = reference(2**s)
    cells, y = [(1, n)], 2**x
    for t in range(2 * s):
        if t or not delayed:
            cells = [(a, k) for a, e in cells for k in marks(e)]
        for i, (a, _) in enumerate(cells):
            r = f(a, f(a, a) - 1)
            cells[i:] = [(f(r, u), k) for u, k in cells[i:]]
            y = f(r, y)
        y //= 2
        if not y or y % 2:
            return bool(y)
    raise ArithmeticError("single-table scan bound exceeded")


@lru_cache(maxsize=4096)
def Z(p, q):
    """Reversed product. The recursion makes no reference to a table width."""
    if not p:
        return q
    if not q or (q >= p and q & (q - 1) == 0):
        return 0
    return Z(Z(p, q + 1), p - 1)


def width_trial(W, n=14, x=2):
    """Emit children on the fly. Test only widths through the first success.

    The 2s cutoff is a guard for this reference implementation. It does not
    appear in the Turing machine. See machine.md for the trial bound.
    """
    if not (1 <= x and n >= 0 and W > 2**x and W % (2**(x + 1)) == 0):
        raise ValueError("need positive x and a width divisible by 2**(x+1)")
    cells, X = [(W - 1, n)], 2**x
    for _ in range(2 * (W - 1).bit_length()):
        H, output = W, []
        for d, e in cells:
            A = Z(H, d)
            U = Z(A, Z(A, A) + 1)
            updated = Z(U, A)
            output.extend((updated, k) for k in marks(e))
            H = 1 + Z(U, H - 1)
        X = Z(H, X) // 2
        if not X or X % 2:
            return bool(X)
        cells = output
    raise ArithmeticError("single-table scan bound exceeded")
