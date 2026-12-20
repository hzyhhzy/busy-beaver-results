"""Enumerate right boundary words and missing moves for a 3 x 7 column copier.

No transitions are read from files.  The binary data code, shifts and
alternating roles are fixed.  The boundary, launch, and exit are searched.
"""
from itertools import product
import argparse

STATES = 'ABC'
EDGES = tuple(product(range(7),(-1,1),STATES))


def core():
    rules = {}

    def put(q,c,w,d,p):
        assert rules.setdefault((q,c),(w,d,p))==(w,d,p)

    # Read from the right and locate the first congruent zero.
    put('A',3,4,-1,'A')
    put('A',4,1,-1,'B')
    put('B',3,1,-1,'C')
    put('B',4,2,-1,'C')
    put('C',4,2,-1,'B')
    # Cursor for 0 or 1. C on the ordinary zero also starts the copier.
    put('C',3,3,1,'C')
    put('B',5,4,1,'C')
    put('C',1,3,1,'B')
    put('C',2,5,1,'A')
    # Two right-moving carriers, each with inverse substitutions.
    for q,p,h,k,temp in [('B','A','B','C',(3,4)),('A','B','C','B',(5,4))]:
        for c,v in enumerate(temp,1):
            put(q,c,v,1,p)
            put(h,v,c,-1,k)
    assert len(rules)==14
    return rules


def extensions(r,word,q,end,goal,cap,i=0,t=0):
    """Solve a bounded local window on its first visit to each blank rule."""
    if i<0:
        if q==end and word==goal:
            yield r
        return
    if i>=len(word) or t>=cap:
        return
    key=q,word[i]
    known=r.get(key)
    if known is None and len(r)>=20:
        return
    for w,d,p in (known,) if known else EDGES:
        if i==0 and d<0 and (w!=goal[0] or p!=end or word[1:]!=goal[1:]):
            continue
        if d>0 and (i+1==len(word) or t+i+3>cap):
            continue
        r[key]=w,d,p
        after=word[:i]+(w,)+word[i+1:]
        yield from extensions(r,after,p,end,goal,cap,i+d,t+1)
        if not known:
            del r[key]


def tails(cap):
    for word in [(0,)]+[(a,) for a in (3,5,6)]+list(product((0,3,5,6),range(1,7))):
        r=core()
        c=word[0]
        if r.setdefault(('A',c),(c,-1,'B'))!=(c,-1,'B'):
            continue
        if r.setdefault(('B',c),(c,-1,'C'))!=(c,-1,'C'):
            continue
        for _ in extensions(r,(3,)+word+(0,),'C','A',(4,4)+word,cap):
            for _ in extensions(r,(5,)+word+(0,),'B','B',(1,4)+word,cap):
                yield word,r.copy()


def text(r):
    def token(q,c):
        if (q,c) not in r:
            return '---'
        w,d,p=r[q,c]
        return str(w)+('R' if d>0 else 'L')+p
    return '_'.join(''.join(token(q,c) for c in range(7)) for q in STATES)


def look(r,tape,i,tail):
    # Use the first ordinary 1 after two ordinary zeros as the data start.
    j=i+1
    while tape.get(j,0)==4:
        j+=1
    if any(tape.get(k,0)!=c for k,c in enumerate(tail,j)):
        return
    if max(tape,default=0)>=j+len(tail):
        return
    left=i
    while tape.get(left,0) in (3,4):
        left-=1
    for base in range(left+3,i-2):
        if [tape[k] for k in range(base-2,base+4)]!=[3,3,4,4,4,4]:
            continue
        raw=[tape[k]-3 for k in range(base,i+1)]
        if any(raw[k:k+2]==[0,1] for k in range(0,len(raw),2)):
            continue
        # Model the final leftward walk. It must stay left of all the data.
        h,q=base-1,'A'
        w={k:c for k,c in tape.items() if k<base}
        for _ in range(40):
            if h>=base:
                break
            key=q,w.get(h,0)
            if key not in r:
                ds=''.join(str(sum(raw[k:k+2])) for k in range(0,len(raw),2))
                yield base,j-base,ds.rstrip('0'),text({**r,key:(1,1,'Z')})
                break
            w[h],d,q=r[key]
            h+=d


def boot(r,tail,limit):
    def start():
        q,i,tape='A',0,{}
        for time in range(limit+1):
            if q=='A' and time:
                for match in look(r,tape,i,tail):
                    yield (time,*match)
                    return
            key=q,tape.get(i,0)
            if key not in r:
                if len(r)<20:
                    for edge in EDGES:
                        r[key]=edge
                        yield from start()
                    del r[key]
                return
            w,d,q=r[key]
            if w:
                tape[i]=w
            else:
                tape.pop(i,None)
            i+=d
    yield from start()


def main():
    p=argparse.ArgumentParser()
    p.add_argument('--limit',type=int,default=1200)
    p.add_argument('--window',type=int,default=9)
    args=p.parse_args()
    count=0
    seen=set()
    for tail,r in tails(args.window):
        count+=1
        for time,base,h,ds,machine in boot(r,tail,args.limit):
            if machine not in seen:
                seen.add(machine)
                print(''.join(map(str,tail)),time,base,h,ds,machine,sep='\t')
    print('Local solutions',count,'distinct blank launches',len(seen))


if __name__=='__main__':
    main()
