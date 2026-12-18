"""A binary 15-state blank-start machine that enters a three-column game.
Start state D here. A canonical relabelling for publication is in dawn15.txt.
"""
from itertools import product
from pathlib import Path
from sys import argv

RAW='1RC0RC_1RD0RD_0LK1RA_1LF1RB_1RN1LF_1LE0LE_0LH1LH_1LO1LI_0RL1LG_1RZ0LI_1RD0LE_0LM0RA_1LJ0RB_0RL1RM_0RA1RJ'
TABLE=RAW.split('_')
E={(chr(i+65),b):(int(t[3*b]),1 if t[3*b+1]=='R' else -1,t[3*b+2])
    for i,t in enumerate(TABLE) for b in (0,1)}

def rename(q='D'):
    names=[q]
    blocks=[]
    for state in names:
        block=''
        for x in (0,1):
            w,d,s=E[state,x]
            if s!='Z' and s not in names:names.append(s)
            block+=str(w)+'LR'[int(d==1)]+('Z' if s=='Z' else chr(65+names.index(s)))
        blocks.append(block)
    return '_'.join(blocks)

def local():
    # (state, word, position) on entry and exit. No operation reads outside
    # the indicated word. A position outside on the last step is permitted.
    yield 'J','01',1,'J','10',-1
    yield 'J','11',1,'G','10',-1
    yield 'J','0',0,'Z','1',1
    for i in '01':
        for j in '01':
            w=i+'1'+j+'1'
            yield 'G','11'+w,5,'G','11'+w,-1
            yield 'G','01'+w,5,'A','00'+w,2
            yield 'E',i+'0'+j+'1',1,'AB'[int(j)],i+'1'+j+'0',4
        t=str(1-int(i))
        for q in 'AB':
            yield q,i+'1',0,q,t+'1',2
        yield 'E',t+'1',1,'E',i+'1',-1
    yield 'A','10',0,'E','01',-1
    yield 'A','00',0,'E','00',-1
    yield 'B','10',0,'E','11',-1
    yield 'B','00',0,'E','01',-1
    yield 'E','0000',1,'J','0110',1

def check_windows(verbose):
    for q,s,p,d,t,r in local():
        state=q
        a=list(map(int,s))
        for k in range(1,16):
            assert 0<=p<len(a),(s,q,p)
            a[p],u,state=E[state,a[p]]
            p+=u
            if p==r and d==state and a==list(map(int,t)):
                if verbose:print(q,s,'->',d,t,'in',k)
                break
        else:raise AssertionError((q,s,state,r,t))

def sim(tape,p,state,n):
    for i in range(n):
        x,d,state=E[state,int(p in tape)]
        (tape.add if x else tape.discard)(p)
        p+=d
    return p,state

def wstep(w,h,m=3):
    assert w and w[-1]=='1' and len(w)<=h
    r=len(w)-1
    L=r-m
    while L>=0 and w[L]=='1':L-=m
    x=('0'*m+w)[L+m:r+m]
    assert x[0]=='0' and len(x)%m==0
    t=w[:r]+(x*((h-r+len(x)-1)//len(x)))[:h-r]
    return t.rstrip('0'),h+1+x.count('1')

def pairs(w,h):
    return '01'*3+''.join(c+'1' for c in w)+'10'*(h-len(w))

def setbits(s,k=0):
    return {k+i for i,c in enumerate(s) if c=='1'}

def roundtrip(w,h,maxtrips=1,verbose=False):
    # Start in J at the end of the last active pair. Normalise
    # tail 01 to 10 by J moves at the end of each round.
    p=5+2*len(w)
    t=pairs(w,h)
    tape=bytearray(t,'ascii')+bytearray(b'0'*200000)
    state='J'
    steps=0
    for trip in range(maxtrips):
        if not w:break
        w,h=wstep(w,h)
        p1=5+len(w)*2
        t=pairs(w,h)
        assert len(t)+4<len(tape)
        moved=False
        for count in range(1,20*(h+6)**2):
            assert 0<=p<=len(t)+3
            u,d,state=E[state,tape[p]-48]
            tape[p]=48+u
            p+=d
            if state=='A':moved=True
            if moved and state=='J' and p==p1:
                if tape[:len(t)].decode()==t:break
        else:raise AssertionError((w,h,state,p))
        assert tape[len(t):len(t)+4]==b'0000'
        steps+=count
        if verbose:print(trip+1,steps,h,len(w),w[:30])
    return w,h,steps

def peelword(s,n):
    """Expand an unbounded, two-track word as a sequence of run lengths."""
    assert s.endswith('1') and n>=1
    d=[0]+[len(b) for b in s.split('0')]
    k=d.pop()
    j=len(d)
    if k%2:
        j-=1
        while d[j]%2:j-=1
    seq=d[:j]+(d[j:]+[k-1])*n
    return '0'.join('1'*i for i in seq[1:])

def check_peel():
    num=0
    for n in range(1,12):
        for w in product('01',repeat=n-1):
            s=''.join(w)+'1'
            for j in (1,2,3,5):
                t=peelword(s,j)
                if t:
                    assert wstep(s,len(t),2)[0]==t.rstrip('0') if len(t)>=n else s[:-1]==t
                else:assert s=='1'
                num+=1
    return num

def main():
    verbose='--verbose' in argv
    assert len(E)==30
    path=Path(__file__).with_name('dawn15.txt')
    if path.exists():assert path.read_text().strip()==rename()
    print(rename())
    check_windows(verbose)
    print('local windows',len(list(local())))
    tape=set()
    assert sim(tape,0,'D',5044)==(36,'J')
    w='1011011101111101111111'
    assert tape==setbits(pairs(w,35),-13)
    print('blank prefix verified',len(tape))
    h=''.join(c for i,c in enumerate(w) if i%3)
    assert list(map(len,h.split('0')))==[0,1,2,3,4]
    print('two-track expansions',check_peel())
    n=0
    for r in range(1,9):
        for v in product('01',repeat=r-1):
            for extra in (0,1,2,4,9):
                roundtrip(''.join(v)+'1',r+extra)
                n+=1
    print('bitwise comparisons',n)
    u,wide,k=roundtrip(w,35,28,verbose)
    print('after 28 rounds',wide,len(u),5044+k,u[:32])

if __name__=='__main__':main()
