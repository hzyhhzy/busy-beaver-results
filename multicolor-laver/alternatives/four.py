"""An 18-instruction evaluator. The input must be provided in advance."""
from itertools import product
import sys

ROWS = ('---4RA4RC1RZ5RA---', '4RD0RD0RB---1LB4LB', '0RB2LB5RC3LC1LC2LC', '---4RD5RA---4LA---')
T = {(chr(i+65), j): row[3*j:3*j+3] for i,row in enumerate(ROWS) for j in range(6)}
used = set()

def run(w, target=None, full=False):
    tape = {i:int(c) for i,c in enumerate(w.replace('0','2')+'3') if c!='0'}
    width = w.count('1')+1
    h,q = 0,'B'
    if target is not None:
        ref = {i:int(c) for i,c in enumerate(target.replace('0','2')+'3') if c!='0'}
        pos = [k for k in range(-len(w)*2-8,2)] if not full else []
    steps = 0
    lim = 200_000_000 if full else 20*(len(w)+3)**2
    while steps < lim:
        key = q, tape.get(h,0)
        if full and key == ('D',3):
            assert tape == {h:3, **{h-i:4 for i in range(1,width-1)}}
            return steps
        if not full and steps and q=='B' and target is not None and h in pos:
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

def test_doubling():
    # The dictionary used for ordinary expansion stays unchanged.
    d = {**T, ('D',3):'5LA', ('A',5):'5LA', ('A',0):'4RD', ('D',5):'1LB'}
    assert {k for k,r in d.items() if r=='---'}=={('D',0),('B',3)}
    for w in range(3,76):
        x = '4'*(w-2)+'3'
        m = {i:int(c) for i,c in enumerate(x)}
        q,h='D',w-2
        for _ in range(2*w*w+2*w-5):
            ins=d[q,m.get(h,0)]
            assert ins!='---'
            m[h]=int(ins[0])
            q,h=ins[2],h+(1 if ins[1]=='R' else -1)
        assert (q,h)==('D',w-1)
        assert m == {i:4 for i in range(h-(2*w-1),h)}
    print('Checked the separate doubling pass at 73 widths.')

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
    assert used == {key for key,ins in T.items() if ins!='---'}
    print('Checked',count,'expansions, 696 singletons, a deletion and',len(used),'instructions.')
    test_doubling()
    for width in ((8,16) if '--long' in sys.argv else (8,)):
        w='1'*(width-5)+'010111'
        print('Width',width,'B to D3',run(w,full=True))

if __name__=='__main__':
    assert __debug__
    check()
