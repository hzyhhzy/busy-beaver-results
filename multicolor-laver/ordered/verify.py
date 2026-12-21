"""Check rule realizations, initializations and exact runtimes. Python 3.10+, standard library."""
import itertools
import json
import re
import sys
from functools import lru_cache
from pathlib import Path

HERE = Path(__file__).resolve().parent

def read(path):
    spec = json.loads((path/'certificate.json').read_text())
    n, k = spec['states'], spec['symbols']
    code = (path/'machine.txt').read_text().strip().split('_')
    num = (path/'transitions.txt').read_text().strip().splitlines()
    assert len(code) == len(num) == n and n < 26
    t = {}
    for s, line in enumerate(num, 1):
        label, *rules = line.split()
        assert int(label) == s and len(rules) == k
        letters = ''
        for c, rule in enumerate(rules):
            assert re.fullmatch(r'\d[LR]\d+', rule)
            w, d, dest = int(rule[0]), rule[1], int(rule[2:])
            assert 0 <= w < k and 0 <= dest <= n
            letters += str(w) + d + (chr(64+dest) if dest else 'Z')
            t[s,c] = w, (1 if d == 'R' else -1), dest
        assert letters == code[s-1]
    assert all(1 <= s <= n for s in spec['roles'].values())
    assert all(0 <= c < k for c in spec['inks'].values())
    for s, c in spec['unused']:
        assert t[s,c] == (c,1,s)
        del t[s,c]
    return t, spec

def rules(t, spec):
    q, v = spec['roles'], spec['inks']
    H, E, x, Y, gx, T, d, e1, d1 = (v.get(k) for k in 'H E x Y gx T d e1 d1'.split())
    cursor, gate = int('F' in q), int('signal' in v)
    assert len({1,2,H}) == 3 and len({1,2,d}) == 3 and (cursor or H != d)
    assert len({d1,e1,x}) == len({d1,e1,Y}) == 3 and x and Y and T != gx
    depth = spec.get('implicit',2)
    assert depth == 2 or (depth == 3 and 'ports' in spec and 'X' in q and not gate and not cursor)
    short = 'edge' in v
    edge = v.get('edge',x)
    if short:
        assert not cursor and not gate and x == Y and len({x,edge,d1,e1}) == 4 and edge
    visited = set()
    def expect(s,r,w,delta,u):
        op = q[s],r
        assert t[op] == (w,delta,q[u] if u else 0), (s,r,op,t[op])
        visited.add(op)
    def right(s,r,w,u): expect(s,r,w,1,u)
    def left(s,r,w,u): expect(s,r,w,-1,u)
    def window(start,i,word,end,dest,target):
        assert len(target) == len(word)
        a, s = list(word), q[start]
        for k in range(40):
            if not 0 <= i < len(a):
                assert (s,i,a) == (q[end],dest,target), (s,i,a,start,end,target)
                return k
            visited.add((s,a[i]))
            a[i],step,s = t[s,a[i]]
            i += step
        raise AssertionError('local path did not leave its window')
    right('M',2,0,'M')
    right('M',1,Y,'A')
    right('A',1,x,'A')
    right('A',2,e1,'D')
    right('D',1,d1,'D')
    if 'X' not in q: right('D',H,1,None)
    end = 'F' if cursor else 'R'
    if depth == 3: left('D',2,d,'U')
    else: right('D',2,d1,end)
    right('R',2,e1,'R')
    right('R',d,d1,'R')
    if cursor:
        right('R',1,d1,'F')
        right('F',2,e1,'F')
        left('F',1,1,'U')
    else:
        left('R',1,d,'U')
    left('U',e1,2,'U')
    left('U',d1,d,'U')
    for head in {x,Y,edge}:
        left('U',head,T,'grow')
        left('grow',head,gx,'grow')
    right('grow',0,edge,'P')
    right('P',gx,x,'P')
    right('P',T,e1,'R')
    assert window(end,0,[H,0],'L',-1,[H,0]) == 1+2*gate
    left('L',e1,2,'L')
    left('L',d1,1,'L')
    left('L',x,2,'W')
    left('W',x,1,'W')
    if short:
        right('W',edge,x,'A')
        right('L',edge,0,'M')
    else:
        right('W',0,0,'M')
    if 'X' in q:
        assert not gate and (Y == x or depth == 3)
        left('X',d1,1,'X')
        left('X',e1,1 if cursor or depth == 3 else d,'U')
        if 'flag' in v:
            flag = v['flag']
            assert flag != 0
            window('D',0,[H,0],'X',-1,[H,flag])
            window(end,0,[H,flag],'L',-1,[H,flag])
            s,w = t[q['D'],H][2],t[q['D'],H][0]
            assert t[q['D'],H][1] == 1
            assert t[s,flag] == (1,1,0)
            visited.add((s,flag))
        else:
            K = v['K']
            assert K not in (H,1,2,d)
            left('D',H,K,'X')
            right('D',K,1,None)
            left(end,K,K,'L')
    if 'ports' in spec:
        assert not gate
        c = spec['ports']
        L, deltas, u = (c[k] for k in ('L','j','leftWin'))
        B, Z0, Z1 = (v[k] for k in ('B','Z0','Z1'))
        assert 0 <= L <= 4 and u == 4 and Z1 and Z0 != B
        if 'X' not in q: deltas = [deltas]
        assert len(deltas) == 1+int('X' in q)
        left('ret',x,B,'ret')
        turn = 're0' if 're0' in q else 'ret'
        left('ret',Y,B,turn)
        if L: window(turn,L-1,[0]*L,'rd',L,[Z1]*L)
        else: right(turn,0,0,'rd')
        right('rd',Z0,Z1,'rd')
        left('rd',B,Z0,'ud')
        left('ud',Z1,Z0,'ud')
        right('ud',0,Z1,'rd')
        for squared,delta in enumerate(deltas):
            assert -3 <= delta <= 3 and L+2*(8-depth+delta) >= u
            # Verify an arbitrary local path on the right, not just a monotone sweep.
            a = [x]*3+endword(v,squared)
            a += [0]*(11-len(a))
            state,pos = q['A'],3
            for j in range(60):
                if pos < 0: break
                assert pos < len(a)
                visited.add((state,a[pos]))
                a[pos],step,state = t[state,a[pos]]
                pos += step
            assert (pos,state) == (-1,q['ret']) and a[:3+delta] == [B]*(3+delta)
            assert j == c.get('local1',j)
            before = [Z1]*u+a[3+delta:]
            post = depth+2-L-2*delta
            after = [1]*(u+post-7+depth)+[2,1,2]+[1]*(4-depth)+[H]
            assert u+post >= 7-depth and len(before) <= 15 and len(after) <= 15
            k = window('rd',u,before+[0]*(15-len(before)),'done',-1,after+[0]*(15-len(after)))
            assert k == c.get('local2',k)
        left('done',Z1,1,'done')
        right('done',0,0,'M')
        for j,s,h,m in run(t,1,[],spec['blank_trials'][0][1]):
            if j < spec['blank_trials'][0][1]: visited.add((s,m.get(h,0)))
        assert visited == set(t), set(t)-visited
        return -int(short)
    if 'X' in q:
        assert not short and not gate and not cursor and Y == x
        B, Z0, Z1, cap = [v[u] for u in ('B','Z0','Z1','end')]
        assert Z1 != 0 and len({B,Z0,cap}) == 3
        for h in (False,True):
            cap0 = endword(v,h)
            window('A',0,cap0+[0]*(4-len(cap0)),'ret',-1,[cap,1,1,H])
        left('ret',x,B,'ret')
        right('ret',0,Z1,'rd')
        left('rd',B,Z0,'ud')
        left('ud',Z1,Z0,'ud')
        right('ud',0,Z1,'rd')
        right('rd',Z0,Z1,'rd')
        window('rd',2,[Z1,Z1,cap],'done',-1,[2,1,2])
        left('done',Z1,1,'done')
        right('done',0,0,'M')
        for j,s,h,m in run(t,1,[],spec['blank_trials'][0][1]):
            if j < spec['blank_trials'][0][1]: visited.add((s,m.get(h,0)))
        assert visited == set(t), (set(t)-visited)
        return 0
    if 'rotor' in v:
        c = v['rotor']
        assert H == 0 and c not in (0,1) and q['rd'] == q['ud'] and not short and not gate and Y == x
        window('A',1,[x,0,0,0,0],'ret',-1,[1,2,1,1,0])
        left('ret',x,c,'ret')
        window('ret',1,[0,0],'rd',2,[c,c])
        right('rd',0,c,'rd')
        left('rd',c,0,'rd')
        window('rd',1,[c,1],'done',-1,[2,1])
        left('done',c,1,'done')
        right('done',0,0,'M')
        for j,s,h,m in run(t,1,[],spec['blank_trials'][0][1]):
            if j < spec['blank_trials'][0][1]: visited.add((s,m.get(h,0)))
        assert visited == set(t), set(t)-visited
        return 0
    # The setup path may temporarily change the first digit of the output suffix.
    r = spec['append']
    assert r in (3,4) and (r == 3 or not gate)
    tail = [2,1,2,1,1,H]
    cap = [E] + tail[9-2*r:]
    if gate:
        assert E == H and v['signal'] != 0
        cap[1] = v['signal']
    else:
        assert E not in {1,2,d,H}
    if short:
        assert r == 4
        cap = [2,E,2,1,1,H]
    window('A',r-3,[x]*(r-3)+[H]+[0]*r,'ret',-1,cap)
    left('ret',x,1,'ret')
    # ret first rewrites Y, then grows the new left end. Stop before rereading Y's cell.
    state = q['ret']
    visited.add((state,Y))
    a,delta,state = t[state,Y]
    assert (a,delta) == (1,-1)
    local = [0]*(1+cursor)
    i = cursor
    for _ in range(40):
        if i == len(local):
            break
        assert i >= 0
        visited.add((state,local[i]))
        local[i],delta,state = t[state,local[i]]
        i += delta
    assert (state,i,local) == (q['R'],1+cursor,[x]+[e1]*cursor)
    if short:
        window('R',1,[e1]+cap[1:],'home',-1,tail)
    else:
        window(end,8-2*r,[d1]*(8-2*r)+cap,'home',-1,tail)
    left('home',d1,1,'home')
    left('home',e1,1,'home')
    if short: right('home',edge,x,'A')
    else: left('home',x,1,'W')
    for j,s,h,m in run(t,1,[],spec['blank_trials'][0][1]):
        if j < spec['blank_trials'][0][1]: visited.add((s,m.get(h,0)))
    assert visited == set(t), (set(t)-visited)
    return gate-int(short)

def endword(v,squared):
    if not squared: return [v['H']]
    return [v['K']] if 'K' in v else [v['H'],v['flag']]

def tape(word, offset=0):
    return {offset+i:c for i,c in enumerate(word) if c}
def run(t,s,word,limit,start=0):
    h = start
    m = tape(word)
    for j in range(limit+1):
        yield j,s,h,m
        if not s or j == limit:
            return
        c,delta,s = t[s,m.get(h,0)]
        if c: m[h] = c
        else: m.pop(h,None)
        h += delta

def initial(width,depth=2):
    return [1]*(width-5)+[2,1,2]+[1]*(4-depth)

def rewrite(w,depth):
    if w[0] == 2: return w[1:]
    if 2 not in w: return initial(2*(len(w)+depth),depth)
    p = w.index(2)
    if 2 not in w[p+1:]: return None
    b = w.index(2,p+1)
    suffix = w[b+1:]
    return [1]*(p-1)+[2]*(depth+suffix.count(1))+[1]*(b-p)+suffix

def one(t,spec,w,squared=False):
    q, v = spec['roles'], spec['inks']
    depth = spec.get('implicit',2)
    nxt = rewrite(w,depth)
    stage = squared and 2 in w
    if nxt is None and 'X' in q and not squared:
        p = w.index(2)
        b = len(w)-p+depth-1
        nxt,stage = [1]*(p-1)+[2]*b+[1]*(b-depth+1),True
    dst, shift = q['M'], 0
    if nxt is not None:
        nxt += endword(v,stage)
        if 'edge' in v and w[0] == 1:
            shift = 1
            if nxt[0] == 1:
                nxt[0] = v['x']
                dst = q['A']
            else:
                nxt[0] = 0
    for j,s,h,m in run(t,q['M'],w+endword(v,squared),20*(len(w)+6)**2):
        if j and nxt and s == dst and m == tape(nxt,h-shift):
            return j-shift,h-shift
        if not s:
            assert nxt is None and w.count(2) == 1
            p = w.index(2)
            final = [v['Y']]+[v['x']]*(p-1)+[v['e1']]+[v['d1']]*(len(w)-p-1)+[1]
            if squared and 'flag' in v:
                final[-1:] = [t[q['D'],v['H']][0],1]
            assert m == tape(final) and h == len(final)
            return j,h
    raise AssertionError(('macro',w,nxt))

def cost(w,gate,depth=2):
    if w[0] == 2: return 1
    if w.count(2) == 1: return len(w)+1
    a, b, *rest = [depth+w[i:].count(1) for i,c in enumerate(w) if c == 2]
    W = depth+w.count(1)
    assert 4 <= b <= a < W
    if depth == 3: return 2*W+(b-2)*(2*W-1)+2*sum(z-2 for z in rest)
    return (2*W+1)*(b-1)+1+2*gate+2*sum(z-1 for z in rest)

def words(t,spec,gate):
    depth = spec.get('implicit',2)
    c = steps = 0
    for k in range(4,12):
        for key in itertools.product((1,2),repeat=k):
            w = list(key)+[1]*(4-depth)
            j,h = one(t,spec,w)
            if 'X' in spec['roles']:
                j2,h2 = one(t,spec,w,True)
                c += 1
                steps += j2
                if w[0] == 1 and w.count(2) == 1:
                    assert j2 == cost(w,gate,depth)+int('flag' in spec['inks'])
                elif 2 in w:
                    assert j == j2 == cost(w,gate,depth)
            elif 2 in w: assert j == cost(w,gate,depth), (j,w)
            c += 1
            steps += j
    return c,steps

@lru_cache(None)
def measured_product(W,gate,depth=2):
    """Product, number of nonidentity expansions and time before processing the last singleton."""
    @lru_cache(None)
    def combine(a,b):
        if a == W: return b,0,1
        value,count,steps = a+1,1,(2*W+1)*(b-1)+1+2*gate
        if depth == 3: steps = 2*W+(b-2)*(2*W-1)
        for remaining in range(b-2,-1,-1):
            value,n,k = combine(value,a+1)
            count += n
            steps += k+2*n*remaining*(a+2-depth)
        return value,count,steps
    return combine(5,4)

def runs(t,spec,gate):
    q, v = spec['roles'], spec['inks']
    depth = spec.get('implicit',2)
    trial = spec['blank_trials']
    assert [x[0] for x in trial] == [8,16,32]
    for W,j,h in trial[:2]:
        for k,s,i,m in run(t,1,[],j): pass
        target = initial(W,depth)+[v['H']]
        if 'edge' in v and 'ports' not in spec:
            target[0] = v['x']
            assert (k,s,i,m) == (j,q['A'],h+1,tape(target,h))
        else:
            assert (k,s,i,m) == (j,q['M'],h,tape(target,h))
    for (W,j,h),(_,j2,h2) in zip(trial,trial[1:]):
        val,_,steps = measured_product(W,gate,depth)
        assert val == W
        more,offset = one(t,spec,[1]*(W-depth))
        # The right cap did not move during arithmetic. Erase the final zero and retry.
        assert j+steps+1+more == j2
        assert h+2+offset == h2
    return [x[1] for x in trial]

def direct_input(path):
    t,spec = read(path)
    line = (path/'machine.txt').read_text().strip()
    goals = [''.join(map(str,initial(W,spec.get('implicit',2))+[spec['inks']['H']])) for W in (8,16,32)]
    if 'edge' in spec['inks'] and 'ports' not in spec:
        goals = [str(spec['inks']['x'])+w[1:] for w in goals]
        print(path.name,line,-spec['roles']['A'],3,*goals)
    else:
        print(path.name,line,spec['roles']['M']-1,3,*goals)

def self_test(t,spec):
    q, v = spec['roles'], spec['inks']
    depth = spec.get('implicit',2)
    # Width 8, starting just before the square of an already evaluated singleton.
    for x,halt in ((4,False),(5,True),(6,False),(7,False)):
        w = [1]*(8-x)+[2]+[1]*(x-depth)
        for j,s,h,m in run(t,q['M'],w+[v['H']],5000):
            if not s:
                assert halt
                break
            if s == q['M'] and m == tape(initial(16,depth)+[v['H']],h):
                assert not halt
                break
        else: raise AssertionError(x)

def main():
    if not __debug__:
        raise SystemExit("Run without -O")
    folders = sorted(HERE.glob('row5-*/'))+sorted(HERE.glob('square-*/'))
    assert folders
    for f in folders:
        if '--direct-input' in sys.argv:
            direct_input(f)
        else:
            t,spec = read(f)
            gate = rules(t,spec)
            if 'X' in spec['roles']: self_test(t,spec)
            print(f.name,'rules',len(t),'short words / steps',words(t,spec,gate),'blank',runs(t,spec,gate))
    import shift, front, sentinel, repeat, compact, four, eight, seven, octet, pair, history, cursor, triple, solo, three_blocks, endpoints, bridge, cascade, tail, turn, compose, triple_criterion
    if '--direct-input' not in sys.argv:
        three_blocks.check()
        endpoints.check()
        triple_criterion.check()
    for f in sorted(HERE.glob('compose-*/')):compose.validate(f,'--direct-input' in sys.argv)
    for f in sorted(HERE.glob('cascade-*/')):cascade.validate(f,'--direct-input' in sys.argv)
    for f in sorted(HERE.glob('bridge-*/'))+sorted(HERE.glob('sixfold-*/'))+sorted(HERE.glob('lower-*/')):bridge.validate(f,'--direct-input' in sys.argv)
    turn.validate(HERE/'turn-7x4','--direct-input' in sys.argv)
    tail.validate(HERE/'tail-3x9','--direct-input' in sys.argv)
    solo.validate(HERE/'solo-5x5','--direct-input' in sys.argv)
    triple.validate(HERE/'triple-7x4','--direct-input' in sys.argv)
    cursor.validate(HERE/'cursor-9x3','--direct-input' in sys.argv)
    history.validate(HERE/'history-7x4','--direct-input' in sys.argv)
    pair.validate(HERE/'pair-4x7','--direct-input' in sys.argv)
    octet.validate(HERE/'octet-3x10','--direct-input' in sys.argv)
    seven.validate(HERE/'seven-9x3','--direct-input' in sys.argv)
    for f in sorted(HERE.glob('eight-*/'))+sorted(HERE.glob('mixed-*/'))+sorted(HERE.glob('wide-*/')):
        eight.validate(f,'--direct-input' in sys.argv)
    four.validate(HERE/'four-10x3','--direct-input' in sys.argv)
    compact.validate(HERE/'compact-3x9','--direct-input' in sys.argv)
    repeat.validate(HERE/'repeat-4x8','--direct-input' in sys.argv)
    sentinel.validate(HERE/'sentinel-3x10','--direct-input' in sys.argv)
    front.validate(HERE/'front-4x7','--direct-input' in sys.argv)
    shift.validate(HERE/'shift-7x4','--direct-input' in sys.argv)
    if '--direct-input' not in sys.argv:
        for W in (8,16,32,64,128,256):
            x,c,steps = measured_product(W,0)
            y,n,k = measured_product(W,1)
            assert x == y == W and c == n and k == steps+2*c
            z,n,t = measured_product(W,-1)
            assert z == W and c == n and t == steps-2*c
            print('width',W,'product steps',steps,'with lookahead',k,'early first cell',t)
if __name__ == '__main__':
    main()
