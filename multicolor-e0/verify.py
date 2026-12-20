"""Reproduce local TM moves and finite growth certificates, using only Python 3."""
from pathlib import Path
from itertools import product
from dataclasses import dataclass
import re

HERE = Path(__file__).resolve().parent
assert __debug__, "Run without -O"


def load(name):
    n, m = map(int, re.search(r'(\d+)x(\d+)', name).groups())
    rows = (HERE / (name + '.txt')).read_text().strip().split('_')
    assert len(rows) == n and all(len(row) == 3*m for row in rows)
    rules = {}
    for i, row in enumerate(rows):
        for c in range(m):
            token = row[3*c:3*c+3]
            if token == '---':
                continue
            w, d, q = token
            assert 0 <= int(w) < m and d in 'LR' and (q == 'Z' or 'A' <= q < chr(65+n))
            rules[chr(65+i), c] = int(w), (1 if d == 'R' else -1), q
    assert sum(t[-1] == 'Z' for t in rules.values()) == 1
    return rules


class TM:
    def __init__(self, rules, q='A', head=0, data=(), base=0):
        self.r = rules
        self.q, self.i, self.time = q, head, 0
        self.t = {i:x for i,x in enumerate(data,base) if x}
        self.used = set()

    def step(self):
        k = self.q, self.t.get(self.i, 0)
        self.used.add(k)
        w, d, self.q = self.r[k]
        if w:
            self.t[self.i] = w
        else:
            self.t.pop(self.i, None)
        self.i += d
        self.time += 1

    def run(self, steps):
        for _ in range(steps):
            self.step()

    def expect(self, q, head, data, base, padding=None):
        target = {i:x for i,x in enumerate(data,base) if x}
        if padding:
            target.update(padding)
        assert (self.q,self.i,self.t) == (q,head,target), (self.time, self.q,self.i,self.t,q,head,target)


def window(r, q, h, inp, out, dest, end):
    t = TM(r,q,h,inp)
    for _ in range(50):
        assert 0 <= t.i < len(inp)
        t.step()
        if not 0 <= t.i < len(inp):
            t.expect(dest,end,out,0)
            return t.used
        assert t.q!='Z'
    raise AssertionError('Window loop')


@dataclass(frozen=True)
class Forest:
    name: str
    kind: str
    roles: str  # P Q B R S T K
    symbols: str
    boot: tuple = ()  # steps, base, initial chain size, width

    @property
    def padded(self):
        return self.name=='Seed5x5'

    @property
    def pad(self):
        return {'Seed5x5':'2','Long3x10':'758','Forest3x9':'1','Seed6x4':'220'}.get(self.name,'')

    def left(self,base=0):
        return {i:int(s) for i,s in enumerate(self.pad,base-1-len(self.pad)) if s!='0'}

    @property
    def reverse_toggle(self):
        return self.name in ('Seed5x5','Forest7x4','Forest8x4','Seed6x4','Carry7x4','Carry8x4')

    @property
    def codes(self):
        return tuple(map(int, self.symbols))

    def tape(self, depths, h, flip=0):
        o,c,f,a,b,x,z,gate,y,*_ = self.codes
        w = [gate]
        for j,(d,e) in enumerate(zip(depths,depths[1:])):
            w.append(a)
            w.extend((z if self.kind=='cap' and flip and j%2 else b,) * (d+1-e))
        L = len(w)-1
        assert h > L
        if self.kind=='cap':
            w.append(c)
        w.append(0)
        w += [f]*(h+2-len(w))
        assert len(w)==h+2
        return w,L

    def advance(self, depths, h):
        d = depths[-1]
        if not d:
            return depths[:-1],h
        k = len(depths)-2
        while depths[k] >= d:
            k -= 1
        block = depths[k:-1]
        assert block[0]==d-1
        new = list(depths[:-1])
        while 2*len(new)-block[(len(new)-k)%len(block)] <= h:
            new.append(block[(len(new)-k)%len(block)])
        nxt = 2*len(new)-block[(len(new)-k)%len(block)]
        if self.kind == 'cap':
            # Every O at h+1, h+2, ... is also written, until reaching the first C.
            pos = h+1
            while nxt == pos:
                new.append(block[(len(new)-k)%len(block)])
                pos += 1
                nxt = 2*len(new)-block[(len(new)-k)%len(block)]
            return new,pos
        if self.kind == 'implicit':
            return new,nxt
        return new,h+1+(nxt!=h+1)

    def check(self, tm, base, ds, h, pad):
        w,L = self.tape(ds,h)
        assert all(pad.get(i,0)==v for i,v in self.left(base).items())
        a,b,z = self.codes[3],self.codes[4],self.codes[6]
        if self.kind=='cap':
            for i in range(1,L+1):
                if w[i]==b and tm.t.get(base+i-1,0)==z:
                    w[i]=z
        tm.expect(self.roles[4],base+L-1,w,base-1,pad)

    def round(self, tm, base, ds, h, pad):
        nd,nh = self.advance(ds,h)
        f = self.codes[2]
        goal = None
        if nd:
            goal = base + 2*(len(nd)-1)-nd[-1]-1
        for _ in range(50*(nh+3)**2):
            tm.step()
            if tm.q=='Z':
                assert not nd
                if self.name=='Long3x10':
                    rest={i:v for i,v in pad.items() if i<base-4}
                    tm.expect('Z',base-3,[1,4,4,3]+[f]*(nh+1),base-4,rest)
                elif self.name=='Forest3x9':
                    tm.expect('Z',base+2,[7,1,1]+[f]*(nh-1),base-1,pad)
                elif self.name=='Carry8x4':
                    assert nh>=3 and base-2 not in pad
                    tm.expect('Z',base+4,[2,2,2,3,2,1]+[f]*(nh-3),base-2,pad)
                elif self.name=='Carry7x4':
                    assert nh>=3
                    tm.expect('Z',base+3,[2,2,2,1,2]+[f]*(nh-3),base-1,pad)
                elif self.name=='Seed6x4':
                    tm.expect('Z',base-2,[2,1,1,3]+[f]*(nh+1),base-4)
                elif self.padded:
                    tm.expect('Z',base-1,[1,2,1]+[f]*nh,base-2)
                else:
                    tm.expect('Z',base,[1]+[f]*(nh+1),base-1,pad)
                return nd,nh
            if nd and tm.q==self.roles[4] and tm.i==goal:
                try:
                    self.check(tm,base,nd,nh,pad)
                    return nd,nh
                except AssertionError:
                    pass
        raise AssertionError((self.name,ds,h,nd,nh))

    def run(self, rounds):
        r = load(self.name)
        tm = TM(r)
        steps,base,n,h = self.boot
        tm.run(steps)
        pad = {i:v for i,v in tm.t.items() if i<base-1}
        ds = list(range(n)) if isinstance(n,int) else list(n)
        self.check(tm,base,ds,h,pad)
        for _ in range(rounds):
            ds,h = self.round(tm,base,ds,h,pad)
        print(self.name, rounds, tm.time, h, len(ds), ' '.join(map(str,ds[:80])))
        return ds,h

    def spec(self):
        P,Q,B,R,S,T,K = self.roles
        o,c,f,a,b,x,z,g,y,*rest = self.codes
        tested = []

        def win(q, inp, out, dest, direction='L'):
            tested.append((q,tuple(inp),tuple(out),dest,len(inp) if direction=='R' else -1))

        def left(q,i,v,p):
            win(q,[i],[v],p)

        def right(q,i,v,p):
            win(q,[i],[v],p,'R')

        close_return = R if self.name=='Forest4x7' or self.reverse_toggle else B
        left(S,b,y,S)
        left(P,y,c,B)
        if self.kind=='cap':
            left(S,z,y,S)
            if self.name=='Seed6x4':
                left(S,0,3,P)
            else:
                right(S,g,g,Q)
            right(S,a,x,P)
            left(B,x,o,S)
            for st,other in ((P,Q),(Q,P)):
                right(st,o,a,other)
                right(st,c,b,other)
            for st,other in ((R,B),(B,R)):
                left(st,a,o,other if self.reverse_toggle else st)
                left(st,b,c,other if self.reverse_toggle else st)
            left(Q,0,o,B if self.reverse_toggle else R)
            left(Q,f,o,B if self.reverse_toggle else R)
            left(P,f,c,B if self.reverse_toggle else close_return)
            carry=0 if self.name in ('Seed6x4','Carry7x4','Carry8x4') else f
            left(P,0,carry,T)
            for st,k,i in ((R,x,a),(close_return,z,z if self.name in ('Long8x4','Seed6x4','Carry7x4','Carry8x4') else b)):
                win(st,[k,o],[i,x],P,'R')
                win(st,[k,c],[i,z],Q,'R')
            win(T,[a,carry],[c,0],S)
        else:
            stop,s,t,*rg = rest
            dual=self.name=='Forest3x9'
            for st in (P,Q):
                other=(Q if st==P else P) if dual else st
                right(st,o,s,other)
                right(st,c,t,other)
                left(st,stop,stop,R)
            for st in (B,R):
                left(st,s,o,st)
                left(st,t,c,st)
            left(Q,f,o,R)
            left(P,f,c,R)
            left(Q,0,stop,R)
            left(K,stop,f,T)
            if self.kind=='hot':
                right(S,g,rg[0],Q)
                right(R,rg[0],g,K)
                right(S,a,x,P)
                left(B,x,o,S)
                right(P,0,t,Q)
                right(R,x,a,K)
                right(R,z,b,K)
                right(K,o,x,Q)
                right(K,c,z,P)
            else:
                assert self.kind=='implicit' and B==S and z==b
                if dual:
                    right(S,o,s,Q)
                    left(Q,t,g,Q)
                    right(Q,s,o,K)
                    right(K,0,1,K)
                else:
                    right(S,g,g,Q)
                right(S,a,s,P)
                left(P,0,c,R)
                for i in (a,b,g):
                    right(R,i,i,K)
                right(K,o,a,P if dual else Q)
                right(K,c,b,Q if dual else P)
            left(T,a,0,S)
        if self.name=='Carry8x4':
            win(T,[b,0],[0,f],T)
            left(T,0,2,'A')
            left('C',2,1,'H')
            right('H',1,2,'H')
            right('H',3,3,T)
            right('G',3,1,'Z')
            return tested
        if self.name=='Carry7x4':
            win(T,[b,0],[0,f],T)
            right(T,0,2,T)
            right('G',3,2,'A')
            right('C',2,1,'Z')
            return tested
        if self.name=='Seed6x4':
            win(T,[b,0],[0,f],T)
            right(B,2,1,'Z')
        else:
            left(T,b,f,T)
        if self.name=='Seed6x4':
            return tested
        if self.name=='Long3x10':
            left('B',1,3,'B')
            left('B',8,4,'B')
            left('B',5,4,'C')
            right('C',7,1,'Z')
        elif self.name=='Forest3x9':
            right(K,f,1,'Z')
        elif self.padded:
            right(T,g,0,'B')
            left('B',f,1,'C')
            left('C',0,2,'D')
            right('D',2,1,'Z')
        else:
            right(T,g,1,'Z')
        return tested

    def windows(self):
        r=load(self.name)
        specs=self.spec()
        for q,before,after,target,exit_at in specs:
            window(r,q,0,before,after,target,exit_at)
        if self.name=='Carry8x4':
            tm=TM(r,'E',1,[0,0,2,0,3,3])
            for _ in range(17):
                assert 0<=tm.i<6
                tm.step()
            tm.expect('Z',6,[2,2,2,3,2,1],0)
            return len(specs)+1
        if self.name=='Carry7x4':
            tm=TM(r,'E',0,[0,2,0,3,3])
            for _ in range(12):
                assert 0<=tm.i<5
                tm.step()
            tm.expect('Z',4,[2,2,2,1,2],0)
            return len(specs)+1
        if self.name=='Seed6x4':
            for w,v,steps,dest,end in [('22011','22013',14,'A',5),('220120','211333',31,'Z',2)]:
                tm=TM(r,'E',3,map(int,w))
                for _ in range(steps):
                    assert 0<=tm.i<len(w)
                    tm.step()
                tm.expect(dest,end,map(int,v),0)
            return len(specs)+2
        return len(specs)

    def small(self, size=7):
        r = load(self.name)
        rows = [[0]]
        n = 0
        for _ in range(size):
            for ds in rows:
                for i in range(7):
                    h = max(3 if self.name in ('Carry7x4','Carry8x4') else 1, 2*(len(ds)-1)-ds[-1]+1)+i
                    w,L=self.tape(ds,h, i%2)
                    tm = TM(r,self.roles[4],L-1,w,-1)
                    pad=self.left()
                    tm.t.update(pad)
                    self.round(tm,0,ds,h,pad)
                    n+=1
            rows=[ds+[e] for ds in rows for e in range(ds[-1]+2)]
        print(self.name,'small',n)


forests=[
    Forest('Forest6x5','cap','DBCAEF-','124132403',(777,-31,30,41)),
    Forest('Forest4x7','cap','DBDCAB-','345126562',(412,0,(0,1,1,2,3,4,5,6,7),10)),
    Forest('Forest4x8','cap','ABACBDC','125367475',(430,2,16,16)),
    Forest('Forest5x6','cap','EBCBDAA','235014254',(169,0,11,11)),
    Forest('Forest3x10','hot','CBACABA','1267839974568',(252,-2,6,9)),
    Forest('Forest4x9','cap','CBCABDA','125367478',(384,-9,(*range(13),*range(12,23)),25)),
    Forest('Forest7x4','cap','DBCAEF-','123210303',(183,-7,(*range(8),*range(7,14)),16)),
    Forest('Forest8x4','cap','DBCAEF-','123210303',(275,-9,(*range(10),*range(9,18)),20)),
    Forest('Long8x4','cap','DBCHEFG','123012323',(1392,-48,
        (0,*[j for i in range(38) for j in [i]*(1+(i in (4,7,10,17,22,26,29)))]),54)),
    Forest('Long3x10','hot','BABCABC','3456725189186',
           (4798,-10,(*range(6),*range(5,16),*range(15,26)),31)),
    Forest('Carry7x4','cap','DBCAEFG','123130203',(515,-10,(*range(13),*range(11,23)),27)),
    Forest('Carry8x4','cap','DBCAEFG','123130203',(2340,-58,62,63)),
    Forest('Forest3x9','implicit','ABACABC','126377778458',(1742,4,(0,0,1,2,1,1),16)),
    Forest('Seed3x9','implicit','ABCBCAC','126373748568'),
    Forest('Seed6x4','cap','ABCDEFF','123310213'),
    Forest('Seed5x5','cap','ABCDEA-','123403123'),
    # Reference from the author's codex/bb13-20 branch.
    Forest('Quad7x4','cap','DBCAFG-','123230103',(128,-2,(0,1,2,3,4,5,5,6,7,8,9,10,11),14))
]


def bits(d, digits):
    return ''.join('1'*j+'0'*(d-j) for j in digits).rstrip('0')


def column_bits(d, w, h, rate, increment=1):
    # h is the number of logical data cells that may be retained this round.
    assert w.endswith('1') and len(w) <= h
    s = '0'*d + w
    r = len(s)-1
    p = r-d
    while s[p]=='1':
        p -= d
    X = s[p:r]
    assert len(X)%d == 0 and X.startswith('0')
    tail = (X*((h+d-r+len(X)-1)//len(X)))[:h+d-r]
    return (s[d:r]+tail).rstrip('0'), h+increment+rate*X.count('1')


def column_digits(d, digits, h, rate, increment=1):
    k = int(digits[-1])
    assert k > 0
    p = len(digits)-1
    while p and int(digits[p-1])>=k:
        p -= 1
    b = digits[p:-1]+str(k-1)
    q,z = divmod(h-p*d, d)
    assert q >= 0
    y = digits[:p]+(b*(q//len(b)+1))[:q]+str(min(z,int(b[q%len(b)])))
    nh = h+increment+(sum(map(int,b)) if rate else 0)
    return y.rstrip('0'),nh


@dataclass(frozen=True)
class Column:
    name: str
    d: int
    rate: int
    roles: str  # J, G1..Gd, A, B, E0, E1
    codes: str  # u,v,f,a,b,s,t,x,y,guard,separator
    boot: tuple  # steps, base, h, active digits, extra ordinary zeros
    increment: int = 1
    shifted: bool = False
    pad: str = ''  # symbols immediately before the guard

    end: int = 0  # if nonzero, a permanent right marker after the last data cell
    second: str = ''  # alternative temporary bits for carrier 1

    toggle: bool = False  # the forward and backward carriers change at each bit
    ring: bool = False  # all d scan states double as the alternating return states
    custom: object = None  # optional generated transition table

    @property
    def tail(self):
        return [6,4] if self.name=='Tail3x7' else [self.end] if self.end else []

    def rules(self):
        return load(self.name) if self.custom is None else self.custom

    @property
    def paired(self):
        return self.name.endswith('x3')

    @property
    def margin(self):
        return int(self.paired)

    def left(self,base):
        k=base-self.d-1-len(self.pad)
        return {k+i:int(v) for i,v in enumerate(self.pad) if int(v)}

    def spec(self):
        J = self.roles[0]
        A,B,E,F = self.roles[-4:]
        u,v,f,a,b,s,t,x,y,g,sep = map(int,self.codes)
        checks=[]
        def test(q,inp,out,dest,direction='L'):
            checks.append((q,tuple(inp),tuple(out),dest,len(inp) if direction=='R' else -1))
        test(J,[a],[f],J)
        test(J,[b],[u if self.shifted else sep],self.roles[1])
        for j in range(self.d):
            q,p = self.roles[j+1],self.roles[1+(j+1)%self.d]
            test(q,[b],[v],p)
            if j==self.d-1:
                if self.shifted:
                    test(q,[a,u],[a,x],A,'R')
                    test(q,[a,v],[a,y],B,'R')
                else:
                    test(q,[a],[x],A,'R')
            else:
                test(q,[a],[u],p)
        for i,(q,p,m,stable,ordbit) in enumerate(((A,E,x,a,u),(B,F,y,b,v))):
            if i and self.second:
                s,t=map(int,self.second)
            forward=(B,A)[i] if self.toggle else q
            back=(F,E)[i] if self.toggle else p
            if self.toggle:
                assert self.d%2 == 0
                ordbit = (v,u)[i]
            test(q,[u],[s],forward,'R')
            test(q,[v],[t],forward,'R')
            if self.ring:
                for k in range(i+1,self.d+1,2):
                    state=self.roles[k]
                    prev=self.roles[k-1 if k>1 else self.d]
                    test(prev,[s],[u],state)
                    test(prev,[t],[v],state)
                    test(state,[m,u],[stable,x],A,'R')
                    test(state,[m,v],[stable,y],B,'R')
                    test(state,[m,0],[sep if i else f,f],self.roles[i])
            else:
                test(back,[s],[u],p)
                test(back,[t],[v],p)
                test(p,[m,u],[stable,x],A,'R')
                test(p,[m,v],[stable,y],B,'R')
            if self.end:
                test(q,[f],[ordbit],p)
                test(q,[self.end],[self.end],p)
            elif not self.paired:
                test(q,[f],[ordbit],p)
                test(q,[0],[u if i and self.rate else 0],p)
            else:
                test(q,[sep,f],[ordbit,sep],p)
                test(q,[sep,0],[u,sep] if self.rate and i else [sep,0],p)
        if self.end:
            suffix=self.tail+[0]*self.increment
            final=[f]*self.increment+self.tail
            test(E,[x]+suffix,[f]+final,J)
            test(F,[y]+suffix,[sep]+final,self.roles[1])
        elif not self.paired:
            test(E,[x]+[0]*self.increment,[f]*(self.increment+1),J)
            if self.rate==0:
                test(F,[y]+[0]*self.increment,[sep]+[f]*self.increment,self.roles[1])
        else:
            # The three-color separator is handled by the queue reader.
            reader='I' if self.name in ('Column11x3','Deep10x3') else 'F' if self.name=='Seed8x3' else 'H'
            test(E,[x],[a],reader,'R')
            test(F,[y],[b],reader,'R')
            test(reader,[sep,0],[f,f if self.increment else 0],J)
        return checks

    def windows(self):
        r=self.rules()
        specs=self.spec()
        for q,before,after,target,exit_at in specs:
            window(r,q,0,before,after,target,exit_at)
        J=self.roles[0]
        f,g=int(self.codes[2]),int(self.codes[9])
        if self.ring:
            assert self.toggle and self.roles[1:3]==self.roles[-2:]
            self.ring_end()
        else:
            self.halt(TM(r,J,0,list(map(int,self.pad))+[g]+[f]*(self.d+10),-len(self.pad)),
                      self.d+1,10-self.margin,self.left(self.d+1))
        return len(specs)+1

    def check(self,tm,base,w,h,pad,leading=0,issued=False):
        _,_,f,a,b,*_,g,sep=map(int,self.codes)
        n=h+self.margin
        assert len(w)+leading<=n
        data=[g]+[a]*self.d+[[a,b][int(i)] for i in w]+[a]*leading+[f]*(n-len(w)-leading)
        if self.end:
            data.extend(self.tail)
        if issued:
            data[self.d+len(w)]=sep
        tm.expect(self.roles[int(issued)],base+len(w)+leading-1-int(issued),data,base-self.d-1,pad)

    def step(self,tm,base,w,h,pad):
        z,j=column_bits(self.d,w,h,self.rate,self.increment)
        for _ in range(50*(j+10)**2):
            tm.step()
            assert tm.q!='Z'
            issued=bool(z and not self.rate and not self.paired)
            if tm.i==base+len(z)-1-int(issued) and tm.q==self.roles[int(issued)]:
                try:
                    self.check(tm,base,z,j,pad,issued=issued)
                    return z,j
                except AssertionError:
                    pass
        raise AssertionError((self.name,w,h,z,j))

    def ring_end(self):
        assert self.pad=='22' and self.codes=='12303131221'
        J=self.roles[0]
        r=self.rules()
        for i in (1,2):
            tm=TM(r,J,0,[i,3])
            tm.run(3)
            tm.expect(J,1,[0 if i==1 else 3,3-i],0)
            tm=TM(r,J,0,[i,0])
            tm.run(6-i)
            tm.expect(J,-1 if i==1 else 0,[3,3],0)
        for k in range(1,self.d+1,2):
            assert r[self.roles[k],2]==((1,1,'Z') if k==1 else (1,-1,self.roles[1]))
        for h in [1,2,3,4,self.d+1,self.d+2,37,120,523]:
            tm=TM(r,J,0,[2]*3+[3]*(self.d+h),-2)
            self.halt(tm,self.d+1,h,self.left(self.d+1))

    def halt(self,tm,base,h,pad):
        f = int(self.codes[2])
        if self.ring:
            assert pad==self.left(base)
            u=base-1-self.d
            tm.run(tm.i-u)
            assert tm.i==u and tm.q==self.roles[0]
            m=self.d+h
            tm.run(4*m+5)
            assert tm.i==u-1 and tm.q in self.roles[1:self.d+1:2]
            tm.step()
            if tm.q!='Z':
                tm.step()
            assert tm.q=='Z' and len(tm.t)>=h+2
            return
        assert pad==self.left(base)
        for i in range(self.d+80):
            assert tm.i < base
            tm.step()
            if tm.q=='Z':
                assert all(tm.t.get(j,0)==f for j in range(base,base+h+self.margin))
                assert len(tm.t)>=h+2
                return
        raise AssertionError(self.name+' failed to halt')

    def small(self):
        r=self.rules()
        d=self.d
        _,_,f,a,b,*_,g,_=map(int,self.codes)
        count=0
        for length in range(1,5):
            for data in product(range(d+1),repeat=length):
                if data[-1]==0:
                    continue
                digits=''.join(map(str,data))
                w=bits(d,data)
                for extra in range(5):
                    h=len(w)+extra
                    tape=[g]+[a]*d+[[a,b][int(i)] for i in w]+[f]*(extra+self.margin)
                    if self.end:
                        tape.extend(self.tail)
                    tm=TM(r,self.roles[0],len(w)-1,tape,-d-1)
                    tm.t.update(self.left(0))
                    z,j=self.step(tm,0,w,h,self.left(0))
                    new,k=column_digits(d,digits,h,self.rate,self.increment)
                    assert (bits(d,map(int,new)),k)==(z,j)
                    if not z:
                        self.halt(tm,0,j,self.left(0))
                    count+=1
        print(self.name,'small',count)

    def run(self, rounds, raw=8):
        r=self.rules()
        cnt,base,h,s,z=self.boot
        w=bits(self.d,map(int,s))
        tm=TM(r)
        tm.run(cnt)
        pad={i:v for i,v in tm.t.items() if i<base-self.d-1}
        assert pad==self.left(base)
        self.check(tm,base,w,h,pad,z)
        mapping = {str(i):bits(self.d,[i]).ljust(self.d,'0') for i in range(self.d+1)}
        table = str.maketrans(mapping)
        for j in range(rounds):
            nw,nh=column_bits(self.d,w,h,self.rate,self.increment)
            ns,nj=column_digits(self.d,s,h,self.rate,self.increment)
            assert nj==nh and ns.translate(table).rstrip('0')==nw
            if j<raw:
                assert self.step(tm,base,w,h,pad)==(nw,nh)
            s,h,w=ns,nj,nw
        print(self.name,raw,tm.time,rounds,h,len(s),s[:64])
        return s,h


@dataclass(frozen=True)
class Joined(Column):
    """A movable right delimiter allows J to serve as G_d."""
    bridge: str = 'C'

    @property
    def slack(self):
        return 2 if self.name=='Join8x4' else 1

    def spec(self):
        J,G=self.roles[:2]
        A,B,E,F=self.roles[-4:]
        U=self.bridge
        u,v,f,a,b,s,t,x,y,g,p=map(int,self.codes)
        assert J==self.roles[self.d] and self.rate in (0,1) and not self.toggle
        checks=[]
        def put(q,l,r,z,d=-1):
            checks.append((q,tuple(l),tuple(r),z,d))
        put(J,[a],[x],A,1)
        put(J,[b],[v],G)
        for i in range(1,self.d):
            put(self.roles[i],[a],[u],self.roles[i+1])
            put(self.roles[i],[b],[v],self.roles[i+1])
        if U:
            if self.slack==2:
                put(A,[0,f],[f,f],U)
            else:
                put(A,[p],[f],U)
            put(U,[x],[p],J)
            put(U,[t],[u],E)
        else:
            checks.append((A,(x,p),(p,f),J,-1,1))
            checks.append((A,(t,p),(u,f),E,-1,1))
        for i,(state,back,mark,normal) in enumerate(((A,E,x,a),(B,F,y,b))):
            if i and self.second:
                s,t=map(int,self.second)
            put(state,[u],[s],state,1)
            put(state,[v],[t],state,1)
            put(back,[s],[u],back)
            put(back,[t],[v],back)
            put(state,[f],[v if i else u],back)
            if (self.slack==2 or self.name=='Join3x9') and not i:
                put(state,[0,0],[0,0],back)
            else:
                put(state,[0],[u if i and self.rate else 0],back)
            put(back,[mark,u],[normal,x],A,2)
            put(back,[mark,v],[normal,y],B,2)
        put(E,[x,0],[p,f],J)
        if self.slack==2:
            put('C',[0],[1],'Z',1)
        elif self.name=='Join3x9':
            put(F,[y,0],[v,p],G)
            put('A',[6],[1],'Z',1)
        else:
            put(J,[g],[1],'Z',1)
        return checks

    def windows(self):
        specs=self.spec()
        r=self.rules()
        for q,before,after,target,exit_at,*pos in specs:
            window(r,q,pos[0] if pos else 0,before,after,target,exit_at)
        f,a,p=map(int,(self.codes[2],self.codes[3],self.codes[10]))
        if self.slack==2:
            window(r,self.roles[0],0,[a,p,f],[p,f,f],self.roles[0],-1)
            for h in range(2,10):
                tm=TM(r,'A',-1,[1,1,0]+[3]*(h+self.d-1),-2)
                for _ in range(18):
                    assert -4<=tm.i<=1
                    tm.step()
                tm.expect('Z',-3,[1,2,1,0]+[3]*(h+self.d),-4)
        else:
            window(r,self.roles[0],0,[a,p],[p,f],self.roles[0],-1)
        if self.name=='Join3x9':
            tm=TM(r,'B',2,[6,4,7])
            tm.run(3)
            tm.expect('Z',1,[1,2,8],0)
        return len(specs)+1

    def check(self,tm,base,w,h,pad,leading=0,issued=False):
        assert not issued or (not self.rate and w and not leading)
        _,v,f,a,b,*_,g,p=map(int,self.codes)
        k=len(w)+leading
        assert k+self.slack<=h
        data=[g]+[a]*self.d+[[a,b][int(i)] for i in w]+[a]*leading+[p]+[f]*(h-k-1)
        if issued:
            data[self.d+k]=v
        tm.expect(self.roles[int(issued)],base+k-1-int(issued),data,base-self.d-1,pad)

    def halt(self,tm,base,h,pad):
        if self.slack==2:
            assert pad==self.left(base)
            tm.run(7*self.d+18)
            tm.expect('Z',base-self.d-3,[1,2,1,0]+[3]*(h+self.d),base-self.d-4)
            return
        if self.name=='Join3x9':
            assert pad==self.left(base)
            tm.run(3*self.d+3)
            tm.expect('Z',base-5,list(map(int,'555661288'))+[5]*(h+self.d-1),base-11)
            return
        assert not pad
        tm.run((3 if self.bridge else 5)*self.d+1)
        f,p=int(self.codes[2]),int(self.codes[10])
        tm.expect('Z',base-self.d,[1,p]+[f]*(h+self.d-1),base-self.d-1)

    def small(self):
        count=0
        r=self.rules()
        d=self.d
        _,_,f,a,b,*_,g,p=map(int,self.codes)
        for size in range(1,5):
            for data in product(range(d+1),repeat=size):
                if not data[-1]:
                    continue
                w=bits(d,data)
                for extra in range(self.slack,self.slack+5):
                    h=len(w)+extra
                    tape=[g]+[a]*d+[[a,b][int(i)] for i in w]+[p]+[f]*(extra-1)
                    tm=TM(r,self.roles[0],len(w)-1,tape,-d-1)
                    tm.t.update(self.left(0))
                    z,j=self.step(tm,0,w,h,self.left(0))
                    new,k=column_digits(d,''.join(map(str,data)),h,self.rate,self.increment)
                    assert (bits(d,map(int,new)),k)==(z,j)
                    if not z:
                        self.halt(tm,0,j,self.left(0))
                    count+=1
        print(self.name,'small',count)


join39=Joined('Join3x9',3,0,'BACBBCCC','12534657878',(2616,8,36,'0033100331',7),pad='5556664',bridge='B')
def gap_encode(logical):
    """Each 0 is the pair 01. Each 1 is a single 1."""
    return logical.replace('0','01')


def gap_physical(w,H):
    assert w and w[-1]=='1' and len(w)<=H
    r=len(w)-1
    j=r-1
    parity=0
    while j>=0 and (w[j]=='1' or parity):
        parity^=int(w[j])
        j-=1
    assert j>=0 and not parity
    cycle=w[j:r]
    remain=H-r
    z=w[:r]+cycle*(remain//len(cycle))+cycle[:remain%len(cycle)]
    return z.rstrip('0'),H+1


def gap_logical(z,H):
    """A second implementation, using the periodic string of column digits."""
    assert z.startswith('00') or z in ('0','')
    if z.endswith('0'):
        return z[:-1],H+1
    # The leading 00 form one guard column. Do not trim the last logical 0.
    d=''.join(str((z[i:i+2]).count('1')) for i in range(0,len(z),2))
    assert z==bits(2,map(int,d))
    k=int(d[-1])
    r=len(d)-2
    while int(d[r])>=k:
        r-=1
    prefix=z[:-1]
    block='0'*(3-k)+d[r+1:-1].translate(str.maketrans({'1':'10','2':'11'}))+'1'*(k-1)
    assert len(block)==2*(len(d)-1-r)
    weight=lambda s:len(s)+s.count('0')
    q,budget=divmod(H-weight(prefix),weight(block))
    j=0
    while j<len(block):
        cost=1+(block[j]=='0')
        if budget<cost:
            break
        budget-=cost
        j+=1
    return prefix+block*q+block[:j],H+1


@dataclass(frozen=True)
class Gap(Column):
    """Parity of ones in the copied interval recovers the item to append."""
    def left(self,base):
        return {base-3:5,base-2:4}

    def spec(self):
        J,L,M,P,Q,E,F=self.roles
        u,v,f,a,b,s,t,x,y,g,_=map(int,self.codes)
        S,T=map(int,self.second)
        checks=[]
        def put(q,l,r,z,d=-1):
            checks.append((q,tuple(l),tuple(r),z,d))
        put(J,[a],[f],J)
        put(J,[b],[f],L)
        put(L,[a],[x],P,1)
        put(L,[b],[v],M)
        put(M,[a],[u],M)
        put(M,[b],[v],L)
        for q,other,ret,back,m,n,w in ((P,Q,E,F,s,t,u),(Q,P,F,E,S,T,v)):
            put(q,[u],[m],q,1)
            put(q,[v],[n],other,1)
            put(ret,[m],[u],ret)
            put(back,[n],[v],ret)
            put(q,[f],[w],ret)
            put(q,[0],[0],ret)
        for mark,plain,dest in ((x,a,J),(y,b,L)):
            put(E,[mark,u],[plain,x],P,2)
            put(E,[mark,v],[plain,y],P,2)
            put(E,[mark,0],[f,f],dest)
        put('D',[4],[1],'Z',1)
        return checks

    def windows(self):
        r=self.rules()
        specs=self.spec()
        for q,l,u,p,e in specs:
            window(r,q,0,l,u,p,e)
        t=TM(r,self.roles[0],1,[4,3])
        t.run(2)
        t.expect('Z',1,[1,2],0)
        return len(specs)+1

    def raw(self,tm,base,w,H,issued):
        J,L=self.roles[:2]
        f,a,b=map(int,self.codes[2:5])
        g=int(self.codes[9])
        assert not issued or w.endswith('1')
        data=[g]+[[a,b][int(c)] for c in w]+[f]*(H-len(w))
        assert len(w)<=H
        if issued:
            data[len(w)]=f
        tm.expect(L if issued else J,base+len(w)-1-int(issued),data,base-1,self.left(base))

    def check(self,tm,base,w,h,pad,leading=0,issued=False):
        assert pad==self.left(base) and not leading
        self.raw(tm,base,gap_encode('00'+w),h,issued)

    def halt(self,tm,base,H):
        self.raw(tm,base,'',H,False)
        tm.run(2)
        tm.expect('Z',base-1,[5,1,2]+[3]*H,base-3)

    def next_raw(self,tm,base,w,H):
        v,K=gap_physical(w,H)
        for _ in range(60*(K+10)**2):
            tm.step()
            assert tm.q!='Z'
            if tm.q==self.roles[int(bool(v))] and tm.i==base+len(v)-1-int(bool(v)):
                try:
                    self.raw(tm,base,v,K,bool(v))
                    return v,K
                except AssertionError:
                    pass
        raise AssertionError((w,H))

    def small(self):
        r=self.rules()
        cases=0
        for n in range(7):
            for word in product('01',repeat=n):
                # Any arrangement is valid for the physical window test.
                z='00'+''.join(word)
                w=gap_encode(z)
                for more in range(5):
                    H=len(w)+more
                    data=[5,4,3]+[4 if c=='0' else 5 for c in w]+[3]*more
                    tm=TM(r,'C',len(w)-1,data,-3)
                    v,K=self.next_raw(tm,0,w,H)
                    if z[-1]=='0' or '01' not in [z[i:i+2] for i in range(2,len(z),2)]:
                        t,J=gap_logical(z,H)
                        assert (v,K)==(gap_encode(t),J)
                    cases+=1
        for H in range(4,50):
            tm=TM(r,'C',3,[5,4,3,4,5,4,5]+[3]*(H-4),-3)
            w,K=self.next_raw(tm,0,'0101',H)
            assert w=='01'
            v,M=self.next_raw(tm,0,w,K)
            assert not v and M==H+2
            self.halt(tm,0,M)
        print(self.name,'small',cases)

    def run(self,rounds,raw=10):
        steps,base,H,digits,_=self.boot
        z='00'+bits(2,map(int,digits))
        w=gap_encode(z)
        tm=TM(self.rules())
        tm.run(steps)
        self.raw(tm,base,w,H,False)
        for i in range(rounds):
            if i<raw:
                w,H=self.next_raw(tm,base,w,H)
            else:
                w,H=gap_physical(w,H)
            z,K=gap_logical(z,H-1)
            assert H==K and w==gap_encode(z)
        ds=''.join(str(z[i:i+2].count('1')) for i in range(2,len(z),2))
        print(self.name,min(raw,rounds),tm.time,rounds,H,len(w),ds[:55])
        return ds,H

gap46=Gap('Gap4x6',2,0,'CBABCDD','12345125333',(8457,-11,48,'2'*19+'01',0),pad='54',second='12')


def gap_certificate(m):
    ds,H=m.run(8192)
    pref='2'*18+'122210'
    assert ds.startswith(pref+'2') and H==8240
    j=(H-4-4*len(pref))//12
    floor=8*9**j//8**j
    assert floor>=max(12000*4**3,64*4*(10**24+2)*(25+10))
    print(m.name,'prefix',pref,'j',j,'floor',floor)

joined4=Joined('Join8x4',5,1,'ABCDEAFGHH','21323210310',(),bridge='B',pad='1')
joined5=Joined('Join6x5',5,1,'ABCDEAFBDC','34212034401',(),bridge='A',second='03')
joined6=Joined('Join5x6',5,1,'ABCDEABEDD','34512035452',(),bridge='')
joined7=Joined('Join4x7',4,1,'ABCDABACC','34512056466',(),bridge='D')
joined=Joined('Join3x8',3,1,'ABCAABBB','34512056776',())


columns=[
    Column('Column10x3',2,1,'BACDEFG','20121120001',(1285,-11,26,'2'*12,1),1,True,'1212111'),
    Column('Column11x3',3,0,'CBADEFGH','12112120000',(1044,-14,20,'33333',2)),
    Column('Column6x4',2,1,'ABCDEFF','12313012323',(1257,-5,36,'2'*11+'1',12)),
    Column('Column5x5',2,1,'DBCBACC','23441234002',(885,0,29,'2'*13,2),2,True,'1411'),
    Column('Column4x6',2,1,'CBACADD','12345215303',(1115,-4,35,'2'*11,12)),
    Column('Column3x8',2,0,'BACACCC','23674567012',(1068,-5,17,'1222122',2),shifted=True,end=1),
    Column('Column3x9',2,0,'CBACBCB','23845867672',(5283,0,52,'2'*22+'1',7),2,True,'4744446',1,'78'),
    Column('Swing3x7',2,0,'ABCBACB','23545454662',(221,-2,10,'022',4),1,True,'',1,'65',True),
    Column('Swing3x8',2,0,'BACABCA','23545450602',(1933,0,42,'2'*12+'1'+'2'*7,2),1,True,'',1,'67',True),
    Column('Deep10x3',3,1,'DBCAEFGH','01112120202',(779,-7,21,'2331',11),0,False,'',0,'01'),
    join39,
    Column('Tail3x7',2,0,'ABCBACB','12434343531',(1131,5,15,'2210022',1),1,True,'444433',6,'54',True),
]

seed3small = Column('Seed8x3',2,0,'ABCDECB','02101010221',(),1,True,second='21',toggle=True)
seed3fast = Column('Fast9x3',2,1,'ABCDEFG','01102102012',(),second='12')
seed3 = Column('Seed9x3',2,0,'ABCDEFG','01201120022',())
seed4 = Column('Seed5x4',2,0,'ABECDBE','12303131221',(),1,True,'22',0,'03',True,True)
seed5 = Column('Seed4x5',2,1,'ABCBDCD','12443014301',(),1,True,'2',0,'04')
seed6 = Column('Seed3x6',2,0,'ABCBACB','12434343551',(),1,True,'',0,'54',True)
seed6d3 = Column('Seed4x6',3,1,'ABCDABDD','23451235402',(),1,True)
seed7 = Column('Seed3x7',2,1,'ABCABCB','23541564662',(),1,True,'',0,'05')



@dataclass(frozen=True)
class Ternary:
    """Two-cell opens and one-cell closes. Physical coordinate base starts the data."""
    name: str = 'Seed11x3'
    roles: str = 'ABCIEDJ'  # P, Q, B, R, K, S, T
    symbols: str = '021220'  # ordinary O, C, marked O, C
    pad: str = '122'         # final two symbols form the gate
    flip: int = 0
    keep: int = 0
    boot: tuple = ()         # steps, base, chain size, width
    final: tuple = (-3,'110',3,-2)   # first cell, output, steps, head
    halt_read: str = 'K1'

    def spec(self):
        rules=[]
        def put(st, inp, out, dst, direction, start=0):
            rules.append((st, tuple(map(int,inp)), tuple(map(int,out)), dst,
                          -1 if direction=='L' else len(inp), start))
        P,Q,B,R,K,S,T=self.roles
        a,b,x,z=self.symbols[:2],self.symbols[2],self.symbols[3:5],self.symbols[5]
        for st,other in [(P,Q),(Q,P)]:
            put(st,'01',a,other,'R')
            put(st,'1',b,other,'R')
        for i,st in enumerate((B,R)):
            dest=(B,R)[i^self.flip]
            put(st,a,'01',dest,'L',1)
            put(st,b,'1',dest,'L')
        put(P,'2','1',B,'L')
        for tail in '02':
            put(P,'0'+tail,'2'+tail,T,'L')
            for head in '02':
                put(Q,head+tail,'01',(R,B)[self.flip],'L')
        put(K,'01',x,P,'R')
        put(K,'1',z,Q,'R')
        put(B,x,'01',S,'L',1)
        put(R,x,a,K,'R',1)
        put((B,R)[self.flip],z,z if self.keep else b,K,'R')
        put(S,a,x,P,'R',1)
        put(S,b,'2',S,'L')
        put(S,z,'2',S,'L')
        put(S,self.pad[-2:],self.pad[-2:],Q,'R',1)
        put(T,a,'10',S,'L',1)
        put(T,b,'2',T,'L')
        put(self.halt_read[0],self.halt_read[1],'1','Z','R')
        return rules

    def windows(self):
        r=load(self.name)
        for q,before,after,target,ep,sp in self.spec():
            window(r,q,sp,before,after,target,ep)
        off,out,steps,head=self.final
        assert off<=-len(self.pad)
        data=self.pad.rjust(-off,'0')+'2'*(len(out)+off)
        tm=TM(r,self.roles[-1],-1,list(map(int,data)),off)
        for _ in range(steps):
            assert off<=tm.i<off+len(out)
            tm.step()
        tm.expect('Z',head,list(map(int,out)),off)
        assert sum(i!='0' for i in out)-len(out)-off>=1
        return len(self.spec())+1

    def tape(self,ds,h,alt=False):
        data=list(map(int,self.pad))
        a,b,z=list(map(int,self.symbols[:2])),int(self.symbols[2]),int(self.symbols[5])
        for i,(p,q) in enumerate(zip(ds,ds[1:])):
            data.extend(a)
            data.extend([z if alt and i%2 else b]*(p+1-q))
        L=len(data)-len(self.pad)
        assert L==3*(len(ds)-1)-ds[-1] and h>L
        return data+[1,0]+[2]*(h-L-1),L

    @staticmethod
    def advance(ds,h):
        if ds[-1]==0:
            return ds[:-1],h
        k=len(ds)-2
        while ds[k]>=ds[-1]:
            k-=1
        B=ds[k:-1]
        stop=ds[:-1]
        j=3*(len(ds)-1)-ds[-1]+1
        assert j<=h
        while True:
            assert j<=h or j==h+1
            for i,d in enumerate(B):
                stop.append(d)
                j+=2
                closes=d+1-B[(i+1)%len(B)]
                if closes and j+closes>h+1:
                    return stop,max(j,h+1)
                j+=closes

    def check(self,tm,ds,h,base=0):
        data,L=self.tape(ds,h)
        k=len(self.pad)
        a,b,z=map(int,(self.symbols[1],self.symbols[2],self.symbols[5]))
        assert len({a,b,z})==3
        i=L-1
        while i>=0:
            if data[i+k]==a:
                i-=2
            else:
                assert data[i+k]==b
                if tm.t.get(base+i,0)==z:
                    data[i+k]=z
                i-=1
        tm.expect(self.roles[5],base+L-1,data,base-k)

    def round(self,tm,base,ds,h):
        zs,j=self.advance(ds,h)
        for _ in range(100*(j+3)**2):
            tm.step()
            if tm.q=='Z':
                assert not zs
                off,out,steps,head=self.final
                tm.expect('Z',base+head,list(map(int,out))+[2]*(j+1-len(out)-off),base+off)
                return zs,j
            if zs and tm.q==self.roles[5] and tm.i==base+3*(len(zs)-1)-zs[-1]-1:
                if tm.t.get(tm.i+1)==1:
                    self.check(tm,zs,j,base)
                    return zs,j
        raise AssertionError((ds,h,zs,j))

    def run(self,rounds):
        tm=TM(load(self.name))
        steps,base,m,h=self.boot
        tm.run(steps)
        ds=list(range(m))
        self.check(tm,ds,h,base)
        for _ in range(rounds):
            ds,h=self.round(tm,base,ds,h)
        print(self.name,rounds,tm.time,h,len(ds),ds[:22])
        return ds,h

    def small(self):
        r=load(self.name)
        count=0
        rows=[[0]]
        off,out,_,_=self.final
        for _ in range(7):
            for ds in rows:
                for k in range(7):
                    h=max(3*(len(ds)-1)-ds[-1]+1,off+len(out)-1)+k
                    data,L=self.tape(ds,h,k%2)
                    tm=TM(r,self.roles[5],L-1,data,-len(self.pad))
                    self.round(tm,0,ds,h)
                    count+=1
            rows=[s+[i] for s in rows for i in range(s[-1]+2)]
        for n in (2,3,4,5,19,100):
            m=n+3
            data,L=self.tape(list(range(m)),2*m-1)
            assert data==list(map(int,self.pad+self.symbols[:2]*(m-1)+'10')) and L==2*m-2
            assert self.advance(list(range(m)),2*m-1)==(list(range(m-1))+[m-2],2*m+1)
        print(self.name,'small',count)


ternary=Ternary()
tri12=Ternary('Tri12x3','JBICKDL','202101','10',1,0,(209,-20,11,23),(-2,'101',6,-1),'I1')
tri13=Ternary('Tri13x3','GBCHKDL','202101','1200',0,0,(510,-5,13,26),(-5,'11110101011',54,-3),'M2')
tris=(ternary,tri12,tri13)


def tri_certificate(model,t=10**24):
    ds,h=model.run(60)
    m=model.boot[2]
    assert ds[:m]==list(range(m-1))+[m-2-(model is tri13)]
    if model is tri12:
        assert ds[11]==8
    assert len(ds)>18 and h>=197
    for p in (18,17,16):
        assert ds[p]>0
        ds=ds[:p]
        k=min(420,(h-3*p)//9)
        assert k>=1
        h=max(h,3*p+63*7**k//6**k-63)
        print('  cut',p,k,h)
    assert h>=32*(t+2)*(max(m,12)+4)


def chain_certificate(model, rounds, cuts, length, t=10**24):
    ds,h=model.run(rounds)
    witnesses=[]
    for p in cuts:
        assert p < len(ds) and ds[p] > 0
        ds=ds[:p]
        assert ds[::-1].index(0)+1 >= 4
        assert h >= 2*p+8
        k=min((h-2*p)//6,512)
        h=max(h,2*p-30+(30*5**k+4**k-1)//4**k)
        witnesses.append((p,k,h))
    # Wait for the prefix ending exactly at the top of the selected path.
    pos=ds.index(length-1)
    ds=ds[:pos+1]
    # Freeze earlier roots. Each uses exactly two physical cells.
    off=len(ds)-1-ds[::-1].index(0)
    h-=2*off
    ds=ds[off:]
    assert ds.count(0)==1 and max(ds)>=2
    assert h >= max(2048,32*(t+2)*(len(ds)+4))
    print('  cuts',witnesses[:-1],witnesses[-1][:2], 'chain',length,'height',length-2)


def unary_check(model):
    for n in [2,3,4,5,17,100,1000]:
        m=n+3
        ds=list(range(m))
        data,L=model.tape(ds,m)
        assert L==m-1 and data[1:m]==[model.codes[3]]*(m-1)
        y,h=model.advance(ds,m)
        assert y==ds[:-1]+[m-2] and h==m+1+(model.kind!='cap')
        if n<100:
            tm=TM(load(model.name),model.roles[4],L-1,data,-1)
            pad=model.left()
            tm.t.update(pad)
            assert model.round(tm,0,ds,m,pad)==(y,h)



def column_certificate(model, prefix, m, t=10**24):
    ds,h=model.run(4096)
    assert ds.startswith(prefix)
    p=len(prefix)
    assert prefix.endswith('0')
    assert int(ds[p])>=2 or (len(ds)>=p+3 and '0' not in ds[p:p+3])
    d=model.d
    assert h >= d*(p+3)
    j=(h-d*p)//(3*d)
    H=2*d*(2*d+1)**j//(2*d)**j
    assert H >= max(12000,64*(t+2)*(m+10))
    if model.name=='Join3x9':
        assert (h,j)==(4132,456) and ds.startswith('003310033031')
        k=(h-10*d)//(3*d)
        assert k==455 and 6*7**k>10**31*6**k
        assert 10**31-21>64*(2*t+2)*15
        assert 2048*t-6>64*(t+2)*16
    print('  prefix',prefix,'j',j,'floor L',H)


def slow_certificate(model,t=10**24):
    assert model.d==3 and model.rate==1 and model.increment==0
    s,h=model.run(4096)
    assert s.startswith('2330')
    witness=[]
    for p in (36,23,12,4):
        assert s[p-1]=='0' and int(s[p])>=2 and h>=3*p+12
        s=s[:p].rstrip('0')
        j=min(1024,(h-3*p)//12)
        h=max(h,3*p+9*10**j//9**j)
        witness.append((p,j,h))
    assert s=='233' and h>=max(12000,64*(t+2)*(6+10))
    print('  slow cuts',witness)


def main():
    for m in tris:
        print(m.name,'windows',m.windows())
        m.small()
        if m.boot:
            tri_certificate(m)
    for model in forests:
        print(model.name,'windows',model.windows())
        model.small()
        unary_check(model)
    gap46.windows()
    gap46.small()
    gap_certificate(gap46)
    for model in columns:
        print(model.name,'windows',model.windows())
        model.small()
    for model in (seed3small,seed3fast,seed3,seed4,seed5,seed6,seed6d3,seed7,joined,joined4,joined5,joined6,joined7):
        print(model.name,'windows',model.windows())
        model.small()
    for model,args in zip(forests,[
          (60,range(73,67,-1),29),
          (60,range(57,51,-1),7),
          (60,range(60,54,-1),15),
          (60,range(57,51,-1),10),
          (60,[35,26,25,20,19],5),
          (60,range(64,58,-1),22),
          (60,range(60,54,-1),13),
          (60,range(62,56,-1),17),
          (60,range(79,73,-1),37),
          (60,range(48,43,-1),25),
          (60,range(65,59,-1),22),
          (60,range(84,78,-1),61),
    ]):
        chain_certificate(model,*args)
    small9=next(m for m in forests if m.name=='Forest3x9')
    ds,h=small9.run(60)
    assert (h,len(ds))==(50,17) and ds[:6]==[0,0,1,2,1,0]
    assert ds[5:]==[0]+[1]*10+[0]
    ks=[]
    for p in range(14,9,-1):
        assert p<len(ds) and ds[p]>0
        ds=ds[:p]
        assert ds[::-1].index(0)+1>=4
        k=min((h-2*p)//6,512)
        h=max(h,2*p-30+(30*5**k+4**k-1)//4**k)
        ks.append(k)
    assert ks==[3,5,10,42,512]
    assert ds[1:5]==[0,1,2,1] and h-2>=32*(10**24+2)*8
    # Baseline run on the author's original four-color record.
    ds,h=forests[-1].run(180)
    assert (len(ds),h)==(143,284)
    column_certificate(columns[0],'2'*11+'1'*13+'0',26)
    column_certificate(columns[1],'3333221333210',16)
    column_certificate(columns[2],'2'*11+'0',13)
    column_certificate(columns[3],'2'*12+'120',16)
    column_certificate(columns[4],'2'*10+'1'+'2'*6+'0',19)
    column_certificate(columns[5],'12221210',9)
    column_certificate(columns[6],'2'*22+'0',24)
    column_certificate(columns[7],'02110',5)
    column_certificate(columns[8],'2'*12+'1'+'2'*6+'0',21)
    slow_certificate(columns[9])
    column_certificate(join39,'0033100',6)
    column_certificate(columns[11],'220'*23,92)
    print('All finite checks passed.')


if __name__=='__main__':
    main()
