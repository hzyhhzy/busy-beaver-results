"""Local filters for one forest round, allowing several different cutoffs."""

from itertools import product

base = 10


def data(a):
    w = ""
    j = 0
    for x in map(int, a):
        w += "C" * (j - x) + "O"
        j = x + 1
    return w[:-1]


def pack(s):
    return sum(
        (((int(z) >> 1) + 2 * (int(z) % 2))) << (base + 2 * k) for k, z in enumerate(s)
    )


def reach(a, h):
    if a[-1] == "0":
        return [a[:-1]]
    d = a[-1]
    j = len(a) - 2
    while a[j] >= d:
        j -= 1
    b = a[j:-1]
    p = a[:-1]
    while len(p) + 1 <= h // 2:
        p += b[(len(p) - j) % len(b)]
    rows = [p]
    for _ in range(h + 5):
        p += b[(len(p) - j) % len(b)]
        if len(data(p)) >= 24:
            break
        rows.append(p)
    return rows


def case(a, h, pat):
    it = iter(pat)
    w = "".join("3" if c == "C" else next(it) for c in data(a))
    i = base + 2 * len(w) - 1
    options = []
    for wanted in reach(a, h):
        s = data(wanted)
        if len(s) >= 24:
            continue
        for k in range(4):
            if k and not s.endswith("OC" * k):
                break
            raw = s[: len(s) - 2 * k]
            fixed = "".join("3" if c == "C" else "0" for c in raw) + "31" * k
            mask = "".join("0" if c == "C" else "3" for c in raw) + "00" * k
            bit = "".join("0" if c == "C" else "2" for c in raw) + "00" * k
            newH = max(len(s) + 1, h + (a[-1] != "0"))
            if newH > 25:
                continue
            trim = base + 2 * (len(s) + 1)
            options.append(
                (
                    base + 2 * len(raw) - 1,
                    pack(fixed),
                    pack(mask),
                    pack(bit),
                    trim,
                    newH - len(s),
                )
            )
    return [
        pack(w + "0" + "2" * (h - len(w))),
        i,
        len(options),
        *sum(map(list, options), []),
    ]


def allcases():
    for l in [2, 3, 4, 5]:
        for z in product("01234", repeat=l - 1):
            a = "0" + "".join(z)
            if a == "00":
                continue
            if any(int(x) > int(y) + 1 for x, y in zip(a[1:], a)):
                continue
            for r in (1, 2, 3, 5, 8):
                for s in sorted(
                    set(
                        [
                            "1" * (l - 1),
                            "2" * (l - 1),
                            ("12" * 4)[: l - 1],
                            ("21" * 4)[: l - 1],
                        ]
                    )
                ):
                    yield case(a, len(data(a)) + r, s)


if __name__ == "__main__":
    with open("local_cases.dat", "w") as f:
        for r in allcases():
            print(*r, file=f)
