"""Local rewrites for two 2-state Champions tables and a seeded variant."""
from itertools import product
from pathlib import Path
import argparse

from verify import TM, load

MODELS=('Wiki2x9','Wiki2x10','Seed2x10')


def action(model,x,w):
    """Return expected state, start of output word, literal output, head."""
    u=len(w)
    left=-2 if x=='7' else -1 if x=='' else 0
    if x=='8':
        v='16'+'662'*u+'61'
    elif '2' in w:
        a,y=w.split('2',1)
        mark={'':'7','7':'511','5':'6','6':'2','9':'9'}[x]
        v=mark+a+'6'*y.count('1')+'662'*y.count('2')+'61'
    elif x=='6':
        v='1'*(u+2)
    elif x=='':
        v='5'+'1'*(u+1)
    elif x=='7':
        v='6'+'8'*(u+1)+'1111'
    elif (x=='5' and model=='Wiki2x10') or (x=='9' and model=='Seed2x10'):
        assert u>=1
        v=('9' if x=='5' else '6')+'8'*(u-1)+'1111'
    else:
        assert x in ('5','9')
        return 'Z',0,'1'+'8'*(u+1),1
    return 'B',left,v,left+len(v)


def inspect(model):
    rules=load(model)
    count=0
    used=set()
    tm=TM(rules)
    tm.step()
    tm.expect('B',1,[7],0)
    for x in ('','5','6','7','8','9'):
        if model=='Wiki2x9' and x=='9':
            continue
        for n in range(9):
            for seq in product('12',repeat=n):
                if not seq and x in ('5','9'):
                    continue
                w=''.join(seq)
                q,l,v,head=action(model,x,w)
                u=x+w
                tm=TM(rules,'B',len(u),map(int,u))
                for _ in range(120*(n+5)**2):
                    tm.step()
                    if tm.q=='Z' or (tm.q=='B' and tm.i>0 and tm.i not in tm.t
                                      and tm.t.get(tm.i-1)==1):
                        break
                tm.expect(q,head,list(map(int,v)),l)
                used|=tm.used
                count+=1
    assert used==set(rules)
    print(model,'words',count,'edges',len(used))


def mod_g(m,n):
    if m==0:
        return (n+2)%3
    return 2*n%3 if m==1 else 0


def phase(m,n):
    """Enter after the leading 6 with m>=4 and no token on the left."""
    r=0
    x=''
    while m>0:
        b=mod_g(m,(n-r)%3)
        if x=='6':
            n=(r+b)%3
            r=0
            x=''
        else:
            if x=='7':
                r+=2
            n=(r+b)%3
            m-=1
            x={'':'7','7':'5','5':'6'}[x]
    if x=='6':
        x=''
        n=mod_g(0,n)
    return x,n


def checks():
    for m in range(4,201):
        for n in range(3):
            tag,result=phase(m,n)
            if m%3==1:
                assert tag=='7' and result==1 and (result+1)%3==2
            elif m%3==2:
                assert tag=='5'
            else:
                assert tag==''
    def g1(n):
        return 2*n+3
    v=g1(g1(3))
    for i in range(100):
        assert v==24*2**i-3 and v%3==0
        v=g1(v)
    print('Residues and finite constants passed.')


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('n',type=int,nargs='?',help='print the seed for f_(omega+2)(n)')
    a=p.parse_args()
    if a.n is not None:
        if a.n<2:
            p.error('Use n >= 2')
        w='9'*a.n+'1'*(2*a.n+1)
        print(Path(__file__).with_name('Seed2x10.txt').read_text().strip())
        print('State B, head',len(w),'tape from 0 through',len(w)-1)
        print(w)
        return
    for model in MODELS:
        inspect(model)
    checks()


if __name__=='__main__':
    main()
