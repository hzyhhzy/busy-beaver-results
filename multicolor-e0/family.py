"""Parametric column machines. Usage: python family.py 4 5 10 (colors, depth, t)."""
import argparse
from dataclasses import replace

from verify import TM, Joined, joined, joined4, joined5, joined6, joined7, columns, load, seed3, seed3small, seed3fast, seed4, seed5, seed6, seed6d3, seed7

# Selected templates. More colors can always be left unused.
BASE = {3:seed3fast, 4:columns[2], 5:seed5, 6:columns[4], 7:seed7,
        8:columns[5], 9:columns[6], 10:columns[6]}


def table_size(r):
    return len({q for q,a in r})


def even_four(d):
    assert d>=2 and d%2==0
    # G1 is B, the last scanner is E. The two return phases use the same ring.
    r=seed4.rules()
    fresh=[chr(65+i) if i<25 else 'q'+str(i) for i in range(5,d+3)]
    cycle=['B',*fresh,'E']
    for j,q in enumerate(cycle):
        nxt=cycle[(j+1)%d]
        if q not in ('B','E'):
            for c in range(4):
                r[q,c]=r[('B','E')[j%2],c]
            if j%2==0:
                r[q,2]=1,-1,'B'
        if j+1<d:
            r[q,0]=1,-1,nxt
        r[q,3]=2,-1,nxt
        if j%2:
            r[q,1]=1,-1,nxt
    model=replace(seed4,d=d,roles=('A',*cycle,'C','D','B',cycle[1]),custom=r)
    # Carrier 1 returns via the first even scanner.
    r['D',0]=0,-1,cycle[1]
    r['D',3]=1,-1,cycle[1]
    model.windows()
    return model


def joined_scanners(core,d):
    assert d>=core.d
    r=core.rules()
    n=table_size(r)
    phases=[*core.roles[1:core.d],*[chr(65+i) if i<25 else 'q'+str(i)
                               for i in range(n,n+d-core.d)],'A']
    u,v,_,a,b,*_=map(int,core.codes)
    for q,nxt in zip(phases,phases[1:]):
        r[q,a]=u,-1,nxt
        r[q,b]=v,-1,nxt
    model=replace(core,d=d,roles=('A',*phases,*core.roles[-4:]),custom=r)
    model.windows()
    assert table_size(r)==d+n-core.d
    return model


def generate(colors, d, compact=False):
    assert colors in BASE and d>=2
    if colors==3 and d==2 and not compact:
        seed3small.windows()
        return seed3small
    if colors>=8 and d>=3:
        return joined_scanners(joined,d)
    if colors==7 and d>=4:
        return joined_scanners(joined7,d)
    if colors==6 and d>=5:
        return joined_scanners(joined6,d)
    if colors==5 and d>=5:
        return joined_scanners(joined5,d)
    if colors==4 and d>=5:
        return joined_scanners(joined4,d)
    if colors==4 and d%2==0 and not compact:
        return even_four(d)
    core=(seed6 if d==2 else seed6d3) if colors==6 else BASE[colors]
    if compact:
        core={3:seed3fast,4:columns[2],5:seed5,
              6:columns[4] if d==2 else seed6d3}.get(colors,seed7)
        assert core.rate
    rules=load(core.name)
    J,G=core.roles[:2]
    H=core.roles[core.d]
    u,v,f,a,b,*_=map(int,core.codes)
    n=table_size(rules)
    fresh=[chr(65+i) if i<25 else 'q'+str(i) for i in range(n,n+d-core.d)]
    chain=fresh+[G]
    for i,q in enumerate(fresh):
        nxt=chain[i+1]
        rules[q,a]=u,-1,nxt
        rules[q,b]=v,-1,nxt
    for q in (J,H):
        w,side,p=rules[q,b]
        assert side==-1 and p==G
        rules[q,b]=w,side,(fresh or [G])[0]
    model=replace(core,d=d,roles=(J,*fresh,*core.roles[1:]),custom=rules,boot=())
    model.windows()
    assert table_size(rules)==n+d-core.d
    return model


def growth_target(d,t):
    # Required width in units of whole columns, not bits.
    return max(12000*d*d,64*(max(t,4)+2)*(t+d+11))


def triple(u,cap):
    """Lower bound after deleting d,d,c with c>=1 after a separator."""
    assert u>=3
    k=u//3
    if k>=2*cap.bit_length():
        return cap
    return min(cap,(13*3**k)//(2**k)-13)


def boost(u,cap):
    """Take three copies of d,d,c,0 and keep integer guarantees only."""
    assert u>=19
    x=u-4
    for i in range(3):
        x=triple(x,cap)
        if x==cap:
            return cap
        if i<2:
            x+=4
    assert x>u
    return x


def columns_needed(d,t,rate,increment):
    """Length of d^L, see lengths.zh-CN.md. No other data or fuel."""
    assert t>=2 and d>=2 and increment in (1,2)
    if rate:
        return t+2
    cap=growth_target(d,t)
    delay=(d in (2,3) and increment==1) or (d==2 and increment==2 and t>=3)
    L=t+2+int(delay)
    u=boost(19,cap)
    while u<cap:
        L+=1
        u=boost(u,cap)
    return L


def input_spec(model,t):
    d=model.d
    L=columns_needed(d,t,model.rate,model.increment)
    h=d*L
    u,v,f,a,b,s,q,x,y,g,p=map(int,model.codes)
    z=h
    desc=[(int(c),1) for c in model.pad]+[(g,1),(a,d),(b,z)]
    if isinstance(model,Joined):
        desc.append((p,1))
        if model.slack==2:
            desc.append((f,1))
        h+=model.slack
    if model.margin:
        desc.append((f,1))
    if model.end:
        desc.append((model.end,1))
    return desc,z-1,h


def selftest():
    for c in range(3,11):
        for d in (2,3,4,5,6,10,32):
            model=generate(c,d)
            assert table_size(model.rules())==d+{3:7-int(d==2),4:3+int(d==3),5:1+int(d<5),6:int(d<5),7:int(d<4)}.get(c,int(d<3))
            alt=generate(c,d,True)
            assert alt.rate and table_size(alt.rules())<=1+table_size(model.rules())
            r=model.rules()
            u,v,f,a,b,s,q,x,y,g,p=map(int,model.codes)
            # Test several short inputs at each depth including d>9.
            for w in ('1','11','1'*d,'1'*d+'0'*d+'1'*d,
                      '10'.ljust(d,'0')+'1'*d,'1'*(2*d+1)):
                for k in (0,1,3):
                    h=len(w)+k
                    tape=[g]+[a]*d+[[a,b][int(i)] for i in w]+[f]*(k+model.margin)
                    if isinstance(model,Joined):
                        tape.insert(1+d+len(w),p)
                        if model.slack==2:
                            tape.append(f)
                        h+=model.slack
                    if model.end:
                        tape.append(model.end)
                    tm=TM(r,model.roles[0],len(w)-1,tape,-d-1)
                    tm.t.update(model.left(0))
                    z,j=model.step(tm,0,w,h,model.left(0))
                    if not z:
                        model.halt(tm,0,j,model.left(0))
            spec,head,width=input_spec(model,4)
            assert head==width-1-getattr(model,'slack',0)
            assert width//d==6+int(not model.rate and (d==2 or d==3 and model.increment==1))
            assert input_spec(alt,2)[-1]==4*d+getattr(alt,'slack',0)
            data=[v for v,count in spec for _ in range(count)]
            tm=TM(r,model.roles[0],head,data,-len(model.pad)-d-1)
            model.check(tm,0,'1'*(head+1),width,model.left(0))
            if d==2:
                model.step(tm,0,'1'*width,width,model.left(0))
        print(c,'colors, offsets for d=2..6',
              [table_size(generate(c,j).rules())-j for j in range(2,7)])


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('colors',type=int,nargs='?')
    parser.add_argument('depth',type=int,nargs='?')
    parser.add_argument('t',type=int,nargs='?',default=4)
    parser.add_argument('--compact',action='store_true',
                        help='use rate 1 for all colors, at most one extra state')
    args=parser.parse_args()
    if args.colors is None:
        selftest()
        return
    if args.colors not in BASE or args.depth is None or args.depth<2 or args.t<2:
        parser.error('Give 3..10 colors, depth >= 2 and t >= 2.')
    model=generate(args.colors,args.depth,args.compact)
    r=model.rules()
    n=table_size(r)
    print('Working states',n,'colors',args.colors,'template',model.name)
    if n<=25:
        rows=[]
        for i in range(n):
            row=''
            for c in range(args.colors):
                edge=r.get((chr(65+i),c))
                if edge is None:
                    row+='---'
                else:
                    w,d,q=edge
                    row+=str(w)+('R' if d==1 else 'L')+q
            rows.append(row)
        print('_'.join(rows))
    else:
        for (q,c),(w,side,p) in r.items():
            print(q,c,w,'R' if side==1 else 'L',p)
    spec,head,h=input_spec(model,args.t)
    print('Start state',model.roles[0],'head',head,'logical width',h,'columns',h//model.d)
    print('Tape from',-len(model.pad)-model.d-1,'as (symbol, count)',spec)
    print('All other cells are zero. This is a seeded run.')


if __name__=='__main__':
    main()
