"""Exact mathematical rules. F counts calls, T uses count stamps.

F(n, h) uses the ordinary positions. B(h) = F(2, h).
program.lam computes the 256th iterate of D on 4, with D(h) = T([], 4, h).
Only run the tiny examples in the main block. No finite resource limit
is part of these recurrences.
"""


def F(n, h, A=()):
    for k, B, f in A:
        for i, (r, C, _) in enumerate(B):
            if len(C) == i == f[i]:
                back = {x: j for j, x in enumerate(f) if B[j][0] < r}

                def move(x):
                    return x if x < i else back.get(x, len(B) + x)

                copies = tuple((s, P, tuple(map(move, p))) for s, P, p in A)
                n = F(n, k, B + copies)
    if h:
        for _ in range(n):
            n = F(n, h - 1, A)
            A = A + ((h - 1, A, range(len(A))),)
    return n + 1


def B(h):
    return F(2, h)


def compose(u, p):
    return lambda x: u(p(x))


def transport(v, f, i, l, m):
    def u(x):
        if x < i:
            return x
        result = x**m
        for _, j, s, p in v:
            y = p(j)
            if f(y) == x and s < l:
                result = y
        return result
    return u


def T(w, n, h):
    for v, _, k, f in w:
        for _, i, l, g in v:
            if f(i) > i or g(i) > i:
                continue
            u = transport(v, f, i, l, n)
            copy = [(z, j, s, compose(u, p)) for z, j, s, p in w]
            n = T(v + copy, n**n, k)

    for _ in range(n * h):
        x = n
        n = T(w, x, h - 1)
        w = w + [(w, x, h - 1, lambda a: a)]
    return n**n


def D(h):
    return T([], 4, h)


if __name__ == "__main__":
    assert B(0) == 3 and B(1) == 5
    assert D(0) == 256
    assert T([], 2, 1) == 2**2048
    print("B(0) = 3, B(1) = 5, D(0) = 256, T([], 2, 1) = 2^2048.")
