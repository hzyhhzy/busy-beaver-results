"""Finite binary-controller search around the Goucher/Astra 24-state program.

Reference https://github.com/apgoucher/wa0_beeper/tree/master/q5
The reference uses E as initial control here. This is a local normal-form
test, not an exhaustive search of 23-state Turing machines. Python 3.10+.
"""
from functools import lru_cache
from itertools import product
from collections import Counter

G24 = ('1LK0LF_1LB1LD_0R-1LI_1LD0LN_0RA1RE_1RX1RP_0RG0RQ_0RH1RQ_'
       '0LW0RS_1LM1LJ_1LF1RK_0LD1LQ_1LT1LT_0LJ1LN_0RW0RE_1LL0RP_'
       '0RC1LU_1RG1RH_0RK1RS_0RI0RM_0LU0LR_1RF1RA_0LB0RO_1RH1RV')
LABELS = 'ABCDEFGHIJKLMNOPQRSTUVWX'


def unpack(code):
    return {(q, b): (int(t[3*b]), 1 if t[3*b+1] == 'R' else -1, t[3*b+2])
            for q, t in zip(LABELS, code.split('_')) for b in range(2)}


def scheme(n, reverse, row6=False):
    # Only the two/three branch states A,V,(X) and the E0,F0,L1 edges are open.
    table = unpack(G24)
    if reverse:
        table.update(unpack(G24.replace('0RC1LU', '0RC0LU').replace(
            '0LU0LR', '1LU1LR').replace('0RG0RQ_0RH1RQ', '0RQ0RG_1RQ0RH')))
    if row6:
        table['C',0]=(0,1,'O')
        table['O',0]=(0,1,'-')
        table['O',1]=(0,1,'E')
        table['W',1]=(0,1,'C')
    return {(s,b):e for (s,b),e in table.items() if s not in 'AVX'
            and (s,b) not in [('E',0), ('F',0), ('L',1)] and s in LABELS[:n]}


def transfer(word, cut):
    for h in range(-1,cut+1):
        yield 'K', h, word
    for h in range(-1,cut):
        yield 'N', h, word
    if cut < len(word):
        w = word[:cut]+'1'+word[cut+1:]
        yield 'F', cut-1, w
        if cut:
            yield 'P', cut, w


def contracts(j, reverse, row6=False):
    # Normal arithmetic entries. Arithmetic may meet Q after any known
    # prefix has been counted, or the unchanged reset sweep in its native polarity.
    for role, w, start in [('F','0111',0), ('E','01',1) if row6 else ('E','011',2)]:
        options = set()
        if not reverse:
            options.add(('H',start,'1'*len(w)))
        for i in range(1,len(w)-start+1):
            h = (1 << i.bit_length())-i
            out = '1'*start+'0'*(h-1)+'1'+'0'*(i-h)+'1'*(len(w)-start-i)
            options.add(('Q',start+i,out))
        yield (role,0,w), options
    # Two short middle lengths, in either order. All four positions on
    # the right of the head are available. There is a 1 immediately left.
    joined = ('0'+'1'*(1+j)+'0').ljust(5,'1')
    split = ('0'+'1'*(2-j)+'0').ljust(5,'1')
    yield ('F',0,joined), set(transfer('11111',5))
    ends = set()
    for d in range(1,5):
        ends.update(transfer('1'*d+'0'+'1'*(4-d),d))
    yield ('F',0,split), ends
    # Warm retry. This test grants access to two known 1s on the left.
    ends = set()
    for k,u,v in product(range(1,6-j),range(3),range(2)):
        raw = ('1'*k+'0'+'1'*j+'0'+'1'*u+'0'+'1'*(1-j)+'0'+'1'*v).rstrip('0')
        if len(raw)<=6:
            ends.update(transfer(raw.ljust(6,'0'),k))
    yield ('E',2,'110000'), ends


def step(conf,edge):
    q,h,w = conf
    b,d,s = edge
    return s, h+d, w[:h]+str(b)+w[h+1:]


def search(n,j,reverse,known=None,row6=False):
    labels = LABELS[:n]
    table = scheme(n,reverse,row6) if known is None else unpack(known)
    clauses = list(contracts(j,reverse,row6))
    fixed = table.copy()
    freed = [s for s in 'AVX' if s in labels]
    stats = Counter()

    @lru_cache(None)
    def fixed_path(k,conf):
        start,goals = clauses[k]
        seen = set()
        while conf not in goals:
            s,h,w = conf
            if not 0<=h<len(w) or s=='-' or conf in seen:
                return False
            seen.add(conf)
            e = fixed.get((s,int(w[h])))
            if e is None:
                return conf
            conf = step(conf,e)
        return True

    def advance(k,conf):
        seen = set()
        while True:
            conf = fixed_path(k,conf)
            if isinstance(conf,bool):
                return conf
            s,h,w = conf
            e = table.get((s,int(w[h])))
            if e is None:
                return conf
            if conf in seen:
                return False
            seen.add(conf)
            conf = step(conf,e)

    def visit(pending,unused):
        stats['nodes']+=1
        groups = {}
        for k,conf in pending.items():
            s,h,w = conf
            entry = s,int(w[h])
            groups.setdefault(entry,[]).append(k)
        if not groups:
            stats['solutions']+=1
            return
        key = max(groups,key=lambda x:len(groups[x]))
        todo = groups[key]
        for dest in labels:
            # Only the first as-yet unnamed branch state need be considered.
            if dest in unused[1:]:
                continue
            for bit,dr in product((0,1),(-1,1)):
                stats['edges']+=1
                e = table[key] = (bit,dr,dest)
                after = pending.copy()
                for k in todo:
                    result = advance(k,step(pending[k],e))
                    if result is False:
                        break
                    if result is True:
                        del after[k]
                    else:
                        after[k]=result
                else:
                    visit(after,unused[1:] if dest in unused else unused)
                del table[key]
    pending = {}
    for k,(conf,_) in enumerate(clauses):
        x = advance(k,conf)
        if x is False:
            return stats
        if x is not True:
            pending[k]=x
    visit(pending,freed)
    return stats


def blank():
    # This simulates the given reference, not a 23-state result.
    table = unpack(G24)
    q,h,w = 'E',0,set()
    for stepno in range(15366):
        if stepno in (337,2827,15365):
            a,m = {337:(8,3),2827:(20,15),15365:(44,39)}[stepno]
            pat = '00'+'1'*a+'0'+'1'*m+'0'+'1'*a+'00'
            assert q=='F' and all((h-a-2+i in w)==(c=='1') for i,c in enumerate(pat))
        b,d,q = table[q,int(h in w)]
        (w.add if b else w.discard)(h)
        h+=d


if __name__=='__main__':
    blank()
    assert search(24,1,False,G24)['solutions']==1
    print('Reference 24: first three roots and five controller windows OK.')
    for j,rev in product((0,1),repeat=2):
        stats = search(23,j,rev)
        print('23', j, rev, dict(stats))
        assert stats['solutions']==0
    from row6 import NAMED
    assert search(24,1,False,NAMED,row6=True)['solutions']==1
    print('Row-6 variant: five controller windows OK.')
    for j,rev in product((0,1),repeat=2):
        stats=search(23,j,rev,row6=True)
        print('23 row-6 encoding',j,rev,dict(stats))
        assert stats['solutions']==0
