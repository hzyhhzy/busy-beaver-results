"""Finite checks for the two-symbol staged counter. No large-number simulation."""
from pathlib import Path


TABLE = "1RB1RA_1RI1RC_0LD1LG_0RE1LD_1RK1RF_1RG0RA_1RA0LH_1LG1LH_1RE0LJ_1LH1LI_1RZ0LL_0LI1LK"
tab = {("ABCDEFGHIJKL"[i], b): row[3*b:3*b+3]
       for i, row in enumerate(TABLE.split("_")) for b in range(2)}


def window(q, p, bits, end, r, result, bound=200):
    assert len(bits) == len(result)
    a = list(map(int, bits))
    for i in range(1, bound+1):
        assert 0 <= p < len(bits), (q, p, bits)
        w, d, q = tab[q, a[p]]
        a[p] = int(w)
        p += 1 if d == "R" else -1
        if q == end and p == r and a == list(map(int, result)):
            return i
    raise AssertionError((q, p, a, end, r, result))


def check():
    assert Path(__file__).with_name("counter12.txt").read_text().strip() == TABLE
    times = []
    for q0 in "ABCDEFGHIJKL":
        n = 0
        a = [0]*25
        q, p = q0, 12
        while q != "Z":
            assert n < 10 and 0 <= p < len(a)
            w, d, q = tab[q, a[p]]
            a[p] = int(w)
            p += 1 if d == "R" else -1
            n += 1
        times.append(n)
    assert times == [5,4,4,3,2,7,6,8,3,10,1,4]
    print("Blank, starts A..L:", *times)
    for q in "ADH":
        window(q, 0, "1", q, 1 if q == "A" else -1, "1")
    window("A", 0, "010", "D", 1, "110")
    window("D", 0, "011", "A", 3, "010")
    window("A", 0, "011", "H", 0, "101")
    window("H", 1, "10", "H", -1, "01")
    window("H", 1, "00", "A", 1, "11")
    window("A", 0, "00", "I", 2, "11")
    window("I", 1, "11", "I", -1, "10")
    window("I", 1, "01", "H", -1, "10")
    window("I", 0, "0101", "H", 2, "1110")
    window("I", 0, "00", "K", 2, "11")
    window("K", 1, "11", "K", -1, "10")
    window("K", 0, "0", "Z", 1, "1")
    window("L", 2, "010", "H", -1, "100")
    count = 0
    for p in range(3, 10):
        pre = "10"*p
        for k in range(3, 20):
            for z in ("", "01101", "1100"):
                def hand(u, t, j, b, tail):
                    src = pre + "1"*u + t + z
                    dst = "10"*j + "1"*(b+1) + "0" + tail + z
                    window("I", 2*p+u, src, "H", 2*j-1, dst)
                hand(2*k+2, "10", p-1, 1, "10"*(k+1)+"0")
                hand(2*k+3, "10", p-1, 3, "0"+"10"*k+"0")
                hand(2*k+2, "01010", p, 2*k+4, "0")
                hand(2*k+2, "0010", p-2, 1, "00"+"10"*(k+2)+"0")
                count += 4
    print(count, "counter handoffs OK")
    for b in range(40):
        x = 2
        for _ in range(b+1):
            x = 3*x + 5
        assert x == (3**(b+3)-5)//2
        assert x % 3 == 2 and x % 2 != b % 2
    print("W2 and residues OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions")
    check()
