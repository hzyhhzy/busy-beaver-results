"""Finite checks of projection and the center test in center.zh-CN.md."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1] / 'ordered'))
from three_blocks import build

def check():
    for N in range(8,513):
        G=N & -N
        a,b=build(N),build(G)
        for x in range(1,N+1):
            org=a[x]
            row=b[(x-1)%G+1]
            assert len(org)%len(row)==0
            assert all((v-1)%G+1==row[j%len(row)] for j,v in enumerate(org))
        for r in [5,6]:
            v=a[r][3%len(a[r])]
            if N==144 and r==5: assert v==96
            assert v*2!=N
    print('Projection and center checks passed through width 512.')
if __name__=='__main__':
    assert __debug__
    check()
