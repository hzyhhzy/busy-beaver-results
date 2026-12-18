"""Finite certificates for four binary Champions entries, 18 December 2026.

Usage: python records/reference.py. Independently read the table strings.
The proof of the upper bounds is in reference.zh-CN.md.
"""
from pathlib import Path


DIR = Path(__file__).resolve().parent
SOURCE = dict(line.split() for line in (DIR / "wiki.txt").read_text().splitlines())
# Local letters used in the proof, in local order, then the actual first state.
TABLES = {
    16: "1RB1RA_0LI1RC_0LD1LG_0RE1LD_0RP1RF_0RF0RA_1LK0LH_1LG1LH_1LJ1LI_0LL1RI_1RA0RN_1RF1RE_0LG0RN_1RZ1RO_1RH1RM_0LH0RO",
    17: "1RB1RA_0LI1RC_0LD1LG_0RE1LD_0RP1RF_0RF0RA_1LK0LH_1LG1LH_1LJ1LI_0LL1RI_1RA0RN_1RF1RE_0LG0RN_1RZ1RO_0LQ1RM_0LQ0RO_0LC1LQ",
    18: "1LB0LM_1LL1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1RE_1RQ1RI_0RH0RC_0RJ1RH_1LQ0RK_1RZ1RL_1LH1RJ_1LA1LM_0LA0RO_0LQ1RP_0LP1RN_0LR1LA_0RI1LR",
    19: "1LB0LM_1RC1RN_1RD1RC_0LE1RQ_1LF1LE_0LG1RE_1RQ1RI_0RH0RC_0RJ1RH_1RZ0RK_1LS1RL_1RK1RJ_1LA1LM_0LO0RO_0LQ1RP_0LA1RN_0LR1LA_0RI1LR_0LS0LB",
}
MAP = {18: "MOIABCDHGJKLNPQREF", 19: "PBCDEFGHIJKLMNOAQRS"}
for n in (16, 17):
    # The initial map in this direction translates wiki letters to local ones.
    key = "BHCDEAGKIJLFMNOPQ"[:n]
    MAP[n] = "".join(chr(65 + key.index(chr(65 + k))) for k in range(n))


def mapped(n):
    code = TABLES[n]
    labels = MAP[n]
    assert len(labels) == n and sorted(labels) == list("ABCDEFGHIJKLMNOPQRS"[:n])
    table = [""] * n
    for i, entry in enumerate(code.split("_")):
        m = ""
        for k in (0, 3):
            w, d, p = entry[k:k+3]
            if p != "Z":
                if n == 18:
                    d = "LR"[d == "L"]
                p = labels[ord(p)-65]
            m += w + d + p
        table[ord(labels[i])-65] = m
    assert "_".join(table) == SOURCE[str(n)]
    return chr(65 + labels.index("A"))


def digits(a):
    return "".join("1"*x + "0" for x in a)


class Check:
    def __init__(self, n):
        self.start = mapped(n)
        self.moves = {}
        self.n = n
        self.nc = 0
        for i, r in enumerate(TABLES[n].split("_")):
            for b in (0, 1):
                w, d, q = r[3*b:3*b+3]
                self.moves[chr(65+i), b] = (int(w), (1 if d == "R" else -1), q)

    def boot(self, end, head, state, left, bits):
        q, p, tape = self.start, 0, set()
        for _ in range(end):
            w, d, q = self.moves[q, int(p in tape)]
            (tape.add if w else tape.discard)(p)
            p += d
        assert (p, q) == (head, state)
        assert tape == {left+i for i, c in enumerate(bits) if c == "1"}
        print(self.n, "local start", self.start, end, "steps", state, p, "ones", len(tape))

    def win(self, word, p, q, target, r, dest, fixed=None):
        assert len(word) == len(target)
        a = list(map(int, word))
        for t in range(1, 151):
            assert 0 <= p < len(a), (self.n, word, t, p, q)
            a[p], d, q = self.moves[q, a[p]]
            p += d
            if q == dest and (q == "Z" or (p == r and a == list(map(int, target)))):
                if fixed is not None:
                    assert fixed == t
                self.nc += 1
                return t
        raise AssertionError((self.n, word, p, q, target, a))

    def halt(self, word, p, q, fixed):
        self.win(word, p, q, word, p, "Z", fixed)


def first(n):
    c = Check(n)
    k = n-16
    c.boot(1091+133*k, -53-5*k, "A", -56-5*k, "100" + digits([5, 46] + [1]*(2+2*k)))
    w = c.win
    for q in "ADHI":
        w("1", 0, q, "1", 1 if q == "A" else -1, q)
    w("010", 0, "A", "110", 1, "D")
    w("011", 0, "A", "101", 0, "H")
    w("00", 0, "A", "10", 0, "I")
    w("011", 0, "D", "010", 3, "A")
    w("10", 1, "H", "01", -1, "H")
    w("10", 1, "I", "11", -1, "I")
    w("000", 2, "H", "111", 1, "A")
    w("100", 2, "H", "011", 3, "M")
    w("0001", 2, "I", "1001", 4, "A")
    w("100", 2, "I", "100", 3, "O")
    w("111", 0, "M", "011", 3, "M")
    w("0110", 3, "M", "0100", 0, "H")
    w("111", 0, "O", "101", 3, "O")
    if n == 16:
        w("10100", 3, "O", "10101", 1, "H")
    else:
        w("10110", 3, "O", "10100", 1, "H")
    c.halt("110", 0, "O", 3)
    print(n, c.nc, "local windows OK")
    # Conditional on the published residue lemma, X=9u+2. The last
    # accumulator has residue 2, independently of all earlier values.
    for u in range(9):
        x = 9*u + 2
        count, rem = divmod(x + 2*(3+2*k) + 1, 3)
        assert count == 3*u + 3 + k and rem == k
        r = count + 1-k
        assert (2 + 2*r + 1) % 3 == 2


# Each line gives b, input right tag W, output after 010, and steps.
END = {
    18: [(11, "", "11011010011", 46), (11, "110", "110110110010011", 78),
         (9, "100110", "110101110011", 18), (9, "110", "110101111", 18),
         (10, "", None, 11)],
    19: [(10, "1", "110100011", 24), (11, "011", "110110100111", 28),
         (11, "111", "1101101110001", 34), (10, "01", "1101000101", 24),
         (11, "0101", "1101101001101", 28), (11, "1101", None, 15)]
}


def read_tail(w):
    ds = []
    w += "000"
    while w[0] == "1":
        k = w.index("0")
        ds.append(k)
        w = w[k+1:]
    return ds, w[1:].rstrip("0")


def second(n):
    c = Check(n)
    k = n-18
    ds = [2]*12 + [1, 2] if n == 18 else [2]*3 + [3]
    tail = "" if n == 18 else "1"
    pos = -48 + 25*k
    c.boot(970-673*k, pos, "G", pos, "00"+digits([11]+ds+[0])+tail)
    w = c.win
    for q in "CRME":
        w("1", 0, q, "1", 1 if q == "C" else -1, q)
    w("010", 0, "C", "110", 1, "R")
    w("011", 0, "C", "101", 0, "M")
    w("00", 0, "C", "10", 0, "E")
    w("011", 0, "R", "010", 3, "C")
    w("10", 1, "M", "01", -1, "M")
    w("10", 1, "E", "11", -1, "E")
    w("00000", 4, "M", "00111", 3, "C")
    w("0001", 1, "G", "0100", 4, "C")
    for v in "01":
        w(v+"00", 2, "E", v+"01", 0, "G")
    w("0"*13 + "1000", 15, "M", "0"*9+"1"*7+"0", 7, "G", 46-6*k)
    w("100", 2, "M", "111", 1, "N")
    w("111", 0, "N", "011", 3, "N")
    w("0110", 3, "N", "0100", 0, "M")
    w("01110", 3, "N", "01000", 3, "C")
    w("110", 0, "N", "000", 0, "M")
    w("10", 0, "G", "10", 2, "J")
    w("111", 0, "J", "011", 3, "J")
    w("011010", 3, "M", "010110", 0, "M")
    w("0"*13+"10010", 15, "M", "0"*6+"1"*11+"0", 4, "G", 79-6*k)
    for i, (b, tag, out, steps) in enumerate(END[n]):
        assert tag.rstrip("0") == tail and sum(d+1 for d in ds) % 3 == b % 3
        assert ds[0] == 2 and all(d > 0 for d in ds)
        word = ("1"*b+"0"+tag).ljust(36, "0")
        if out is not None:
            w(word, 0, "J", ("010"+out).ljust(36, "0"), 0, "M", steps)
            ds, tail = read_tail(out)
            # Adding any number of 2 digits does not change the residue.
        else:
            assert i == len(END[n])-1
            c.halt(word, 0, "J", steps)
    print(n, c.nc, "local windows and", len(END[n]), "stages OK")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Assertions are required")
    first(16)
    first(17)
    second(18)
    second(19)
