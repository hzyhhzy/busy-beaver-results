"""Check dual use of the unary mover in source.txt from one of the OLS builds."""
import sys
from pathlib import Path
from itertools import product

assert __debug__
build = Path(sys.argv[1] if len(sys.argv)>1 else str(Path(__file__).resolve().parent)).resolve()
sys.path.insert(0, str(build))
from verify import read, trace, word
T = read('source.txt')
PUSH = 'DS2' in T
EDGE = 'DS2' if PUSH else 'DS'

def compare():
    n = steps = 0
    for p, q in product(range(1,131), (1,2,4,8,16,32,64,128)):
        # Cover all small dyadics and both possible next bits of the payload.
        for payload in ('0111001', '101101'):
            data = '1'*(p+2)+'0'*(q-1)+'10'+payload
            out = trace(T,'AL',data,p+q+1,lambda s,h,t:s in (EDGE,'ZR'))
            stack = word(p-1,q,1,0) if PUSH else word(p,q,0,0)
            expect = ('ZR',0,payload) if p<q else (EDGE,0,'00'+stack+payload)
            assert out[:3] == expect, (p,q,out,expect)
            n += 1
            steps += out[-1]
    print(n,'power-of-two comparisons,',steps,'steps')

def move():
    n = steps = 0
    entry = 'AR' if 'KREV' in T else ('AJ' if 'BPP' in T else 'BC4')
    for x,a,H,tail in product(range(1,26,2), (1,3,5,7,15), (2,4,6,12), ((4,8), (3,6,8,3), (7,5,3,4,12,3,3))):
        # The fresh destination has two (Push) or three (OLS) initial 1s.
        initial = 2 if PUSH else 3
        data = '1'*x + '0'*6 + word(a,a+3,H+1,*tail,initial)
        if entry=='AR':data='1'*x + '0'*4 + word(a,H+1,*tail,initial)
        out = trace(T,'ML',data,x-1,lambda s,h,t:s==entry)
        stack = (H-1,0,0) if PUSH else (H,0)
        expect = (entry,a if entry=='AJ' else 2*a+2,word(a,a+3,*stack,*tail,x+initial-1))
        if entry=='AR':expect=(entry,0,word(a-1,H-1,0,0,*tail,x+1))
        assert out[:3] == expect, (x,a,H,tail,out,expect)
        n += 1
        steps += out[-1]
    print(n,'mover runs,',steps,'steps')

if __name__=='__main__':
    if not __debug__: raise SystemExit("must run without -O")
    move()
    compare()
