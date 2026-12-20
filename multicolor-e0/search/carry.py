"""Synthesize a six-state, four-symbol forest controller with a moving delimiter."""
from itertools import permutations, product
import argparse

P,Q,B,R,S,T=range(6)
Z=25
LEFT=-1
RIGHT=1
CHOICES=tuple(product(range(4),(-1,1),range(6)))


def encode(r):
    def cell(q,i):
        if (q,i) not in r:
            return '---'
        c,d,s=r[q,i]
        return f'{c}{"R" if d==RIGHT else "L"}{chr(65+s)}'
    return '_'.join(''.join(cell(q,i) for i in range(4)) for q in range(6))


def core(a,b,x,z,e,rev,keep):
    r={}
    def add(q,c,d,s,w):
        edge=(w,d,s)
        if r.setdefault((q,c),edge)!=edge:
            raise ValueError
    try:
        for q in (P,Q):
            add(q,1,RIGHT,q^1,a)
            add(q,2,RIGHT,q^1,b)
        for q in (B,R):
            add(q,a,LEFT,q^rev,1)
            add(q,b,LEFT,q^rev,2)
        add(P,3,LEFT,B,2)
        add(S,a,RIGHT,P,x)
        add(S,b,LEFT,S,3)
        add(S,z,LEFT,S,3)
        add(B,x,LEFT,S,1)
        add(Q,3,LEFT,R^rev,1)
        add(Q,0,LEFT,R^rev,1)
        add(P,0,LEFT,T,e)
        add(R,x,RIGHT,T,a)
        # The close passes through state B before the return scan.
        add(B^rev,z,RIGHT,T,z if keep else b)
        add(T,1,RIGHT,P,x)
        add(T,2,RIGHT,Q,z)
    except ValueError:
        return None
    return r


def exits(r,word,q,head,goal,steps,halt=False):
    """Only branch at transitions the active window actually reads."""
    if q==Z:
        if halt:
            yield dict(r)
        return
    if not 0<=head<len(word):
        if not halt and (word,q,head)==goal:
            yield dict(r)
        return
    if steps<=0:
        return
    key=q,word[head]
    def take():
        c,d,s=r[key]
        new=word[:head]+(c,)+word[head+1:]
        yield from exits(r,new,s,head+d,goal,steps-1,halt)
    if key in r:
        yield from take()
        return
    if halt:
        r[key]=(1,1,Z)
        yield from take()
        del r[key]
    if len(r)>=23:
        return
    for v,d,s in CHOICES:
        if not halt and not 0<=head+d<len(word):
            if (s,head+d)!=goal[1:] or goal[0][head]!=v:
                continue
        r[key]=(v,d,s)
        yield from take()
    del r[key]


def cleanup(steps):
    for a,b,x,z in permutations(range(4)):
        for e,rev,keep in product(range(4),range(2),range(2)):
            r=core(a,b,x,z,e,rev,keep)
            if not r:
                continue
            for u in exits(r,(a,e),T,0,((2,0),S,-1),steps):
                for v in exits(u,(b,e),T,0,((e,3),T,-1),steps):
                    yield (a,b,x,z,e,rev,keep),v


def find(width,steps):
    total=matched=0
    found=set()
    for params,r in cleanup(steps):
        total+=1
        for size in range(1,width+1):
            for gate in product(range(4),repeat=size):
                a=params[0]
                for u in exits(r,gate+(1,),S,size-1,(gate+(a,),P,size+1),20):
                    matched+=1
                    for v in exits(u,gate+(2,0),S,size-1,None,45,True):
                        key=gate,encode(v)
                        if key in found:
                            continue
                        found.add(key)
                        print('codes',params,'gate',''.join(map(str,gate)),key[1])
    print('Local candidates',total,'gate entries',matched,'halting pairs',len(found))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--width',type=int,default=4)
    p.add_argument('--steps',type=int,default=5)
    args=p.parse_args()
    find(args.width,args.steps)
