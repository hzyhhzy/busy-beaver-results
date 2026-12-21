"""Short-row induction at arbitrary widths 3*2^n, shared by solo and triple.
A pair (h,j) represents h*2^n-j. All reductions of 2^n have explicit moduli.
"""
def boundary(g_mod_24):
    assert g_mod_24 in (16,8)
    rows = {}
    for i in range(1,9):
        for h in (1,2,3):
            r = [(h,i-1)]
            while r[-1] != (3,0):
                block,offset = r[-1]
                assert block >= h and 0 <= offset < i
                if offset == 0:
                    # row G or 2G is the corresponding shifted identity
                    y = (block+1,i-1)
                else:
                    ref = rows[block,offset]
                    assert 24 % len(ref) == 0
                    # The column is h*G+1-i, the zero-based subscript h*G-i.
                    y = ref[(h*g_mod_24-i) % len(ref)]
                assert y[0]>block or (y[0]==block and y[1]<offset)
                assert 0 <= y[1] < i
                r.append(y)
            rows[h,i] = r
    return rows

def build(W):
    a = [None]*(W+1)
    a[W] = range(1,W+1)
    for x in range(W-1,0,-1):
        r = [x+1]
        while r[-1] != W:
            line = a[r[-1]]
            r.append(line[x % len(line)])
        a[x] = r
    return a

def check():
    for W in (12,24):
        a = build(W)
        assert a[5][3 % len(a[5])] == a[5][7 % len(a[5])] == W
    a = build(16)
    assert tuple(a[6])==(7,8,15,16) and len(a[5])==4
    for parity,g in enumerate((16,8)):
        rows = boundary(g)
        def col(x,j):
            line = rows[x]
            return line[(j-1)%len(line)]
        assert [len(rows[1,i]) for i in range(1,8)] == (
            [3,2,2,12,2,4,4] if not parity else [3,6,2,4,2,4,8])
        assert [col((h,2),6) for h in (1,2,3)] == [(3,0),(2,0),(3,0)]
        for h in (1,2,3):
            third = col((h,8),7)
            assert third[1]==1
            fourth = col(third,7)
            assert fourth[1]==0
            if fourth[0]==3:
                sixth = (h,8)
            else:
                # Shifted ordinary width 2G or G. The row 6, column 2 lemma applies.
                sixth = (3,8)
            assert col(col(sixth,6),6)==(3,0)
        print('n mod 2 =',parity,'short periods',
              [[len(rows[h,i]) for i in range(1,9)] for h in (1,2,3)])
    # Extra numerical checks against the full table, independent of the induction.
    for n in range(4,12):
        G = 1<<n
        rows = boundary(G % 24)
        a = build(3*G)
        for (h,i),r in rows.items():
            assert [block*G-j for block,j in r] == a[h*G-i]
        assert a[5][3%len(a[5])]==3*G

if __name__=='__main__':
    assert __debug__
    check()
