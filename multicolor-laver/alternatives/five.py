"""A 17-instruction evaluator. The input must be provided in advance."""
from itertools import product
import sys

ROWS = ('3RE3RA1RZ2RA','3RD---3LB1LB','0RC0RD0LC1LC','2RA3RD---3LA','2RE0LB2LC---')
T = {(chr(i+65), j): row[3*j:3*j+3] for i,row in enumerate(ROWS) for j in range(4)}
used = set()

def run(w, target=None, full=False):
    tape = {i:int(c) for i,c in enumerate(w+'2') if c!='0'}
    width = w.count('1')+1
    h,q = 0,'C'
    if target is not None:
        ref = {i:int(c) for i,c in enumerate(target+'2') if c!='0'}
        pos = [k for k in range(-len(w)*2-8,2)] if not full else []
    steps = 0
    lim = 200_000_000 if full else 20*(len(w)+3)**2
    while steps < lim:
        key = q, tape.get(h,0)
        if full and key == ('D',2):
            assert tape == {h:2, **{h-i:3 for i in range(1,width-1)}}
            return steps
        if not full and steps and q=='C' and target is not None and h in pos:
            if len(tape)==len(ref) and all(tape.get(h+i)==v for i,v in ref.items()):
                return steps
        ins = T[key]
        assert ins != '---', (key, w, h, tape)
        used.add(key)
        if ins[0]=='0': tape.pop(h,None)
        else: tape[h]=int(ins[0])
        h += 1 if ins[1]=='R' else -1
        steps += 1
        q = ins[2]
        if q=='Z':
            assert not full and target is None
            return steps
    raise AssertionError((w, target, h, q, tape))

def check():
    count = 0
    for n in range(4,15):
        for bits in product('01',repeat=n-2):
            w='1'+''.join(bits)+'1'
            if w.count('0')<2: continue
            a,g,u=w.split('0',2)
            b=u.count('1')+1
            assert run(w, a[1:]+'0'*b+'1'+g+u)
            count+=1
    for p in range(1,25):
        for g in range(1,30):
            assert run('1'*p+'0'+'1'*g) == p+g+2
    assert run('00111','0111')==1
    assert all(T[q,0][1]=='R' for q in 'ABCDE')
    assert used == {key for key,ins in T.items() if ins!='---'}
    print('Checked',count,'expansions, 696 singletons, a deletion and',len(used),'instructions.')
    for width in ((8,16) if '--long' in sys.argv else (8,)):
        w='1'*(width-5)+'010111'
        print('Width',width,'C to D2',run(w,full=True))

if __name__=='__main__':
    assert __debug__
    check()
