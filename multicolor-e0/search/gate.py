"""Find a gate and a blank-tape startup for the 3x9 implicit-cursor model."""
from itertools import product
import argparse

STATES=range(3)
CHOICES=tuple(product(range(9),(-1,1),STATES))
HALT=(1,1,25)


def core():
    # A is the matching state, B its alternate on rightward scans,
    # C moves left inside the queue. Codes are fixed in forest section 12.
    r={}
    def put(q,w,d,z,v):
        e=(v,d,z)
        assert r.setdefault((q,w),e)==e
    for q in (0,1):
        put(q,1,1,1-q,5)
        put(q,2,1,1-q,8)
        put(q,4,-1,2,4)
        put(q,6,-1,2,2-q)
    for q in (0,2):
        put(q,5,-1,q,1)
        put(q,8,-1,q,2)
    put(0,0,-1,2,2)
    put(1,0,-1,2,4)
    put(0,3,1,0,5)
    put(0,7,-1,0,8)
    put(1,3,-1,0,0)
    put(1,7,-1,1,6)
    put(2,3,1,2,3)
    put(2,7,1,2,7)
    put(2,1,1,0,3)
    put(2,2,1,1,7)
    put(2,4,-1,1,6)
    return r


def gates(r,gate,lim):
    # The return to the gate and the root step may both consume the first
    # matched open. The final root has no open to its right.
    def walk(case,word,q,i,j):
        if q==25:
            if case==2:
                yield dict(r)
            return
        if i==len(word) and case<2 and q==0 and word==gate+(3,):
            if case==0:
                yield from walk(1,gate+(1,),0,len(gate)-1,0)
            else:
                yield from walk(2,gate+(0,6),0,len(gate)-1,0)
            return
        if j>=lim or not 0<=i<len(word):
            return
        k=q,word[i]
        def step():
            w,d,z=r[k]
            yield from walk(case,word[:i]+(w,)+word[i+1:],z,i+d,j+1)
        if k in r:
            yield from step()
            return
        if case==2:
            r[k]=HALT
            yield from step()
            del r[k]
        if len(r)>=26:
            return
        for e in CHOICES:
            r[k]=e
            yield from step()
        del r[k]
    yield from walk(0,gate+(1,),2,len(gate)-1,0)


def starts(r,gate,lim):
    def simulate(q,i,j,t):
        while j<=lim:
            if j and q==0 and t.get(i) in (3,7) and not t.get(i+1):
                base=i
                while t.get(base-1) in (3,7):
                    base-=1
                for k in range(base,i+1):
                    if tuple(t.get(p,0) for p in range(k-len(gate),k))!=gate:
                        continue
                    h=max(t)-k
                    if h<=i+1-k or any(t.get(p)!=6 for p in range(i+2,k+h+1)):
                        continue
                    depth=0
                    ds=[]
                    for x in range(k,i+1):
                        if t[x]==3:
                            ds.append(depth)
                            depth+=1
                        else:
                            depth-=1
                            if depth<0:
                                break
                    else:
                        ds.append(depth)
                        if max(ds)>=2:
                            yield j,k,tuple(ds),h,dict(r)
                            return
            key=q,t.get(i,0)
            if key not in r:
                for e in CHOICES:
                    r[key]=e
                    yield from simulate(q,i,j,dict(t))
                del r[key]
                return
            v,d,q=r[key]
            if q==25:
                return
            if v:
                t[i]=v
            else:
                t.pop(i,None)
            i+=d
            j+=1
            if abs(i)>lim//4+32:
                return
    yield from simulate(0,0,0,{})


def encode(r):
    def tok(k):
        if k not in r:
            return '---'
        v,d,q=r[k]
        return f'{v}{"R" if d==1 else "L"}{chr(65+q)}'
    return '_'.join(''.join(tok((q,x)) for x in range(9)) for q in STATES)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--steps',type=int,default=2000)
    p.add_argument('--window',type=int,default=9)
    args=p.parse_args()
    r=core()
    assert len(r)==23
    count=0
    seen=set()
    ans=set()
    for gate in product(range(9),repeat=2):
        for t in gates(r,gate,args.window):
            count+=1
            ident=gate,encode(t)
            if ident in seen:
                continue
            seen.add(ident)
            for j,k,ds,h,u in starts(t,gate,args.steps):
                s=encode(u)
                if s not in ans:
                    print('gate',gate,'steps',j,'base',k,'depths',ds,'width',h)
                    print(s)
                    ans.add(s)
    print('Gate matches',count,'distinct matches',len(seen),'launched',len(ans))


if __name__=='__main__':
    main()
