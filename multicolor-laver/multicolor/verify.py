"""Independent certificate checks for the seeded three-copy machines.
Python 3.10+, standard library only. Counts states from 1; 0 means halt.
The proof of termination at a threshold uses the argument in proof.zh-CN.md.
"""
import json
import re
from pathlib import Path
from itertools import product
from functools import cache
import sys

HERE=Path(__file__).resolve().parent

def sparse(seq, start=0):
    return {i:x for i,x in enumerate(seq,start) if x}

@cache
def rows(width):
    """Ordinary finite Laver table with positive representatives."""
    assert width>1 and not width&(width-1)
    r={width:tuple(range(1,width+1))}
    for a in range(width-1,0,-1):
        b=a+1
        items=[b]
        while b!=width:
            upper=r[b]
            x=upper[a%len(upper)]
            assert b<x<=width
            b=x
            items.append(b)
        assert not len(items)&(len(items)-1)
        r[a]=tuple(items)
    return r

def expected(p,t):
    if not p:return t
    assert t>=1
    W=1<<max(p.bit_length(),(t-1).bit_length())
    column=(1<<(t-1).bit_length())-t
    row=rows(W)[W-p]
    return W-row[(column-1)%len(row)]

class Check:
    def __init__(self,path):
        info=json.loads((path/'certificate.json').read_text(encoding='ascii'))
        self.name=path.name
        n,k=info['states'],info['symbols']
        self.n,self.k=n,k
        assert self.name==f'q5-{n}x{k}' and 2<=k<=10 and 1<=n<26
        self.q,self.i=info['roles'],info['inks']
        self.trials=info['blank_trials']
        self.free={tuple(x) for x in info['unused']}
        self.used=set()
        assert all(1<=a<=n for a in self.q.values())
        assert all(0<=b<k for b in self.i.values())
        assert self.i['v']==1
        assert len({self.i['pending'],self.i['sep'],0})==3
        assert len({self.i[x] for x in ('G','bg','M')})==3
        assert self.i['U']!=self.i['F']
        self.table={}
        parts=[]
        for num,line in enumerate((path/'transitions.txt').read_text(encoding='ascii').splitlines(),1):
            s,*cells=line.split()
            assert int(s)==num and len(cells)==k and num<=n
            part=''
            for j,c in enumerate(cells):
                a,d,b=re.fullmatch(r'([0-9])([LR])(\d+)',c).groups()
                a,b=int(a),int(b)
                assert 0<=a<k and 0<=b<=n
                self.table[num,j]=(a,d,b)
                part+=str(a)+d+('Z' if not b else chr(64+b))
            parts.append(part)
        assert len(self.table)==n*k
        assert sum(d==0 for w,m,d in self.table.values())==1
        assert '_'.join(parts)==(path/'machine.txt').read_text(encoding='ascii').strip()
        for s,j in self.free:assert self.table[s,j]==(j,'R',s)

    def edge(self,q,read):
        assert (q,read) not in self.free,(self.name,q,read)
        self.used.add((q,read))
        return self.table[q,read]

    def step(self,q,h,tape):
        b,d,u=self.edge(q,tape.get(h,0))
        if b:tape[h]=b
        else:tape.pop(h,None)
        return u,h+(1 if d=='R' else -1)

    def rules(self):
        # Logical read/write implications, independent of the SAT synthesis.
        def col(x):return self.i[x] if isinstance(x,str) else x
        count=0
        def rule(q,rs,w,d,u):
            nonlocal count
            if not isinstance(rs,tuple):rs=(rs,)
            for x in rs:
                got=self.edge(self.q[q],col(x))
                want=(col(w),d,self.q[u] if u else 0)
                assert got==want,(self.name,q,x,got,want)
                count+=1
        rule('pop','sep',0,'R','pop')
        rule('pop','pending','v','R','row')
        rule('row','pending','v','R','row')
        rule('row','sep','G','R','next')
        rule('row',0,'pending','L','seed')
        rule('begin','pending','a','R','begin')
        rule('begin',0,'cut','L','source')
        rule('seed','v','cut','L','source')
        rule('take','a','tr','R','middle')
        rule('middle',('m','pending'),'cr','R','middle')
        rule('middle',(0,'sep'),'pending','L','cutend')
        rule('cutend','cr','sep','L','left')
        rule('left','cr','m','L','left')
        rule('left','tr','cut','L','source')
        rule('source',('a','v'),'sl','L','source')
        rule('source',(0,'base'),'seam','L','append')
        rule('append','v','al','L','append')
        rule('append',0,'v','R','right')
        rule('right','al','v','R','right')
        rule('right','seam','base','R','return')
        rule('return','sl','a','R','return')
        rule('return','cut','m','L','take')
        rule('next',('m','pending'),'F','L','seek')
        rule('next',0,1,'R',None)
        rule('next','sep','sep','L','finish')
        rule('seek','bg','U','L','seek')
        rule('seek','M','bg','R','back')
        rule('seek','G','G','R','reset')
        rule('back','U','bg','R','back')
        rule('back','F','bg','R','next')
        rule('reset','U','M','R','reset')
        rule('reset','F','bg','R','next')
        rule('finish','bg','sep','L','last')
        rule('last','bg','m','L','restore')
        if 'wipe' in self.q:
            rule('last','M','sep','L','wipe')
            rule('last','G','sep','L','kill')
            rule('wipe','M','sep','L','wipe')
            rule('wipe','G','sep','L','kill')
            rule('kill','v','sep','L','kill')
        else:
            rule('last',('M','G'),'sep','L','kill')
            rule('kill',('M','G','v'),'sep','L','kill')
        rule('kill',0,0,'R','pop')
        rule('restore',('M','bg'),'m','L','restore')
        rule('restore','G','m','L','seed')
        return count

    def ports(self):
        c=self.i
        x,m,e,b=(c[t] for t in ('base','m','sep','pending'))
        source={c['a'],c['v']}
        goals=[
            ([x,m,m,e],'begin',4,lambda w:all(y in source for y in w)),
            ([x,m,e,b],'source',-1,lambda w:w[:3]==[c['sl'],c['sl'],c['cut']] and w[3] in {b,m}),
            ([x,m,m,m],'next',4,lambda w:w==[c['G']]+[c['bg']]*3)
        ]
        out=[]
        for raw,name,target,accept in goals:
            state,h,tape=self.q['take'],0,sparse(raw)
            for j in range(81):
                w=[tape.get(i,0) for i in range(4)]
                if state==self.q[name] and h==target and accept(w):
                    out.append((j,''.join(map(str,w))))
                    break
                assert 0<=h<4 and state,(self.name,raw,state,h,w)
                state,h=self.step(state,h,tape)
            else:raise AssertionError((self.name,raw))
        return out

    def blank(self):
        q,h,t=1,0,{}
        N=self.trials[0][0]
        assert N in (12,16)
        assert len(self.trials)>=(3 if N==12 else 2)
        s=0
        for size,when,head in self.trials:
            assert N==size and s<when<100000
            while s<when:
                q,h=self.step(q,h,t)
                s+=1
            p=N-5
            w=[1]*p+[self.i['base']]+[self.i['m']]*(N-8)+[self.i['sep']]+[self.i['pending']]*(N-6)
            assert (q,h,t)==(self.q['take'],head,sparse(w,h-p))
            N*=2
        return [row[1] for row in self.trials]

    def copies(self):
        c=self.i
        count=0
        for s,L,u,bound,x in product(range(8),range(8),range(4),(0,c['sep']),sorted({c['pending'],c['m']})):
            if not s and (not bound or x!=c['m']):continue
            tail=[c['sep'],c['pending'],c['sep'],c['pending'],c['pending']]
            src=([c['a'],1]*s)[:s]
            raw=src+[1]+[x]*L+[bound]+[c['pending']]*u+tail
            result=[1]*(s+1)+[c['base']]+[c['m']]*(L+1)+[c['sep']]+[c['pending']]*(s+u)+tail
            want=sparse(result,-s-2)
            q,h,t=self.q['seed'],s,sparse(raw)
            for j in range(4096):
                if (q,h,t)==(self.q['take'],-1,want):break
                q,h=self.step(q,h,t)
            else:raise AssertionError((self.name,s,L,u,bound,x,t,want))
            count+=1
        return count

    def calculate(self,p,pending,spare):
        # Independent product check, including the actual terminal tape.
        c=self.i
        w=[1]*p
        z=p
        for t in pending:
            w+=[c['sep']]+[c['pending']]*t
            z=expected(z,t)
        w+=[c['sep']]+[c['pending']]*spare
        end=len(w)
        s,h,data=self.q['row'],p,sparse(w)
        if not z:
            ref=sparse([1]*spare,end-spare)
        else:
            j=(1<<spare.bit_length())-spare
            final=[1]*z+[c['G']]+[c['M']]*(j-1)+[c['bg']]*(spare-j+1)+[1]
            ref=sparse(final,end+1-len(final))
        for n in range(2000000):
            if not s:
                assert z and h==end+1 and data==ref,(self.name,p,pending,z,h,data,ref)
                return 1
            if (s,h)==(self.q['row'],end) and data==ref:
                assert not z
                return 0
            s,h=self.step(s,h,data)
        raise AssertionError((self.name,p,pending,spare))

    def arithmetic(self):
        total=[0,0]
        for p,t,b in product(range(1,11),range(1,15),(5,10)):
            total[self.calculate(p,[t],b)]+=1
        for p,t,u in product(range(1,7),range(1,7),range(1,6)):
            total[self.calculate(p,[t,u],9)]+=1
        return total

    def run(self):
        count=self.rules()
        ports=self.ports()
        blank=self.blank()
        copies=self.copies()
        totals=self.arithmetic()
        assert len(self.used)+len(self.free)==self.n*self.k,(self.name,set(self.table)-self.used-self.free)
        print(self.name,'logical checks',count,'ports',ports,'blank steps',blank,
              'copies',copies,'zero/positive',totals,'physical entries',len(self.used),flush=True)

def main():
    if not __debug__:raise RuntimeError('Assertions must be enabled')
    for i in range(3,13):
        t=rows(1<<i)
        assert len(t[5])<=8 and len(t[1])<=16
    paths=[HERE/s for s in sys.argv[1:]] or sorted(HERE.glob('q5-*'),reverse=True)
    assert paths
    for path in paths:Check(path).run()
if __name__=='__main__':main()
