"""Print the literal input for a fixed-control forest machine, n >= 2."""
import argparse
from verify import HERE, TM, forests, load, ternary, tris

# Shortest seeded table in this directory for each alphabet.
BEST = {3:'Seed11x3',4:'Seed6x4',5:'Seed5x5',6:'Forest5x6',
        7:'Forest4x7',8:'Forest4x8',9:'Forest3x9',10:'Forest3x10'}
ALL = {m.name:m for m in (*tris,*forests)}


def initial(model,n):
    """State, head, first listed position, literal tape, width."""
    assert n>=2
    m=n+3
    if model in tris:
        return (model.roles[5],2*m-3,-len(model.pad),
                model.pad+model.symbols[:2]*(m-1)+'10',2*m-1)
    _,c,f,a,_,_,_,g,*_ = model.symbols
    pad = model.pad
    end = c+'0' if model.kind=='cap' else '0'+f
    return model.roles[4],m-2,-1-len(pad),pad+g+a*(m-1)+end,m


def check(model,n):
    q,i,base,tape,h = initial(model,n)
    tm=TM(load(model.name),q,i,list(map(int,tape)),base)
    ds=list(range(n+3))
    if model in tris:
        model.check(tm,ds,h)
        target,new_h=model.round(tm,0,ds,h)
    else:
        pad=model.left()
        model.check(tm,0,ds,h,pad)
        target,new_h=model.round(tm,0,ds,h,pad)
    assert target==ds[:-1]+[n+1]
    assert new_h==h+1+(model in tris or model.kind!='cap')
    return tm.time


def tiny(model,m):
    if model in tris:
        data,L=model.tape(list(range(m)),2*m-1)
        tm=TM(load(model.name),model.roles[5],L-1,data,-len(model.pad))
    else:
        data,L=model.tape(list(range(m)),m)
        tm=TM(load(model.name),model.roles[4],L-1,data,-1)
        tm.t.update(model.left())
    if model.name=='Carry8x4' and m==1:
        tm.run(756)
        model.check(tm,-31,list(range(34)),35,{})
        ds,h=list(range(34)),35
        for _ in range(60):
            ds,h=model.round(tm,-31,ds,h,{})
        assert (tm.time,h,len(ds))==(5148,152,91)
        for p,k in zip(range(70,64,-1),(2,3,5,10,42,512)):
            assert ds[p]>0 and min((h-2*p)//6,512)==k
            ds=ds[:p]
            h=max(h,2*p-30+(30*5**k+4**k-1)//4**k)
        assert ds[:33]==list(range(33)) and h>=32*(10**24+2)*37
        return 'S34 with h=35 after 756'
    if model.name=='Carry7x4' and m==1:
        tm.run(6)
        for j in range(80):
            tm.expect('F',-1-j,[3],1+j)
            tm.run(2*(2+2*j)+3)
        return 'diverges'
    while tm.time<=507 and tm.q!='Z':
        tm.step()
    assert tm.q=='Z' and tm.time<=507
    if model.name=='Tri13x3':
        assert tm.time==(507,102)[m-1]
    return tm.time


def short_chain():
    """Literal macro recurrences, dropping every exposed final root at zero cost."""
    cases={'cap':(1043,2049,240),'hot':(1049,2048,454),
           'implicit':(1040,2048,364),'ternary':(701,2048,201)}
    for key,certificate in cases.items():
        m=ternary if key=='ternary' else next(x for x in forests if x.kind==key)
        b=3 if m is ternary else 2
        ds=list(range(5))
        h=4*(b-1)+1
        steps=0
        while h<2048:
            assert ds[-1]>0
            ds,h=m.advance(ds,h)
            while ds[-1]==0:
                ds.pop()
            steps+=1
            assert ds[:4]==[0,1,2,3] and len(ds)>4
        assert ds[4]==2 and (steps,h,len(ds))==certificate
        print(key,'S5 certificate',steps,h,len(ds))
        for p in (4,5,6,103,2048):
            old_h=h+(b-1)*(p-4)
            after,new_h=m.advance(list(range(p))+[p-2],old_h)
            assert after[:p+9]==list(range(p))+[p-3,p-2,p-1]*3
            width=new_h+sum(after[p+1:p+9])
            assert width>=9*p+2021 and width**2>=32*max(p,6)*(p+4)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('colors',type=int,choices=BEST,nargs='?')
    p.add_argument('n',type=int,nargs='?',default=4)
    p.add_argument('--model',choices=ALL,help='override the default for this alphabet')
    args=p.parse_args()
    if args.colors is None:
        if args.model:
            p.error('Give the number of colors.')
        for model in ALL.values():
            print(model.name,'one/two vertices',tiny(model,1),tiny(model,2),'first round steps',*[check(model,n) for n in (2,3,4,5,16,100)])
        short_chain()
        print('All literal inputs passed.')
        return
    if args.n<2:
        p.error('Use n >= 2.')
    name=args.model or BEST[args.colors]
    if not name.endswith('x'+str(args.colors)):
        p.error('The model is for a different alphabet.')
    model=ALL[name]
    q,i,base,tape,h=initial(model,args.n)
    print(name,'(input, not a blank-tape run)')
    print((HERE/(name+'.txt')).read_text().strip())
    print('State',q,'head',i,'width',h)
    print('Tape from',base,'through',base+len(tape)-1)
    print(tape)
    print('All unlisted positions are 0.')


if __name__=='__main__':
    main()
