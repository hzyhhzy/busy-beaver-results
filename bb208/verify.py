"""Bounded, standalone check of the 208-state machine. Python 3.10+.
Run without -O. See ATTRIBUTION.md for the four-symbol machine and writer.
"""
from pathlib import Path
import hashlib
import re

if not __debug__:
    raise RuntimeError("Assertions must be enabled.")
HERE = Path(__file__).resolve().parent
CERT = HERE / "certificate"
SHA256 = "42a1f3b3e35442bb5a4df304f636231e1952393ee124cde3ada910bc74759b11"
CODE = {s: tuple(map(int, bits)) for s, bits in
        zip(".01#", ("00", "11", "10", "01"))}


def parse(source):
    tokens = re.findall(r'[A-Za-z_][A-Za-z_0-9]*|[^ \r\n\t]', re.sub(r'--[^\n]*','',source)) + ['']
    pos = 0
    def eat(expected=None):
        nonlocal pos
        s = tokens[pos]
        if expected is not None and s != expected:
            raise SyntaxError((expected, s, tokens[pos-4:pos+8]))
        pos += 1
        return s
    def term(env):
        t = None
        while tokens[pos] not in (')','in',''):
            s = eat()
            if s == 'let':
                name = eat()
                eat('=')
                value = term(env)
                eat('in')
                v = ((term([name]+env),), value)
            elif s == '(':
                v = term(env)
                eat(')')
            elif s in ('\\','λ'):
                ns = []
                while tokens[pos] != '.':
                    ns.append(eat())
                eat('.')
                v = term(ns[::-1]+env)
                for _ in ns:
                    v = (v,)
            else:
                v = env.index(s)
            t = v if t is None else (t,v)
        if t is None:
            raise SyntaxError(('empty', tokens[pos-4:pos+8]))
        return t
    t=term([])
    eat('')
    return t


def tokens(t):
    if isinstance(t,int): return 'N'*t+'H'
    if len(t)==1: return 'E'+tokens(t[0])
    return 'A'+tokens(t[0])+tokens(t[1])


def inline(term):
    """Expand a leading let whose right-hand side is closed."""
    (body,),v = term
    def sub(t,i):
        if type(t)==int:
            if t<i: return t
            if t==i: return v
            raise ValueError("Not a top-level let.")
        return tuple(sub(a,i+(len(t)==1)) for a in t)
    return sub(body,0)

DIRECT={'A':'11100','E':'1100','H':'100','N':'10','X':'000'}
def direct(t):
    return ''.join(DIRECT[c] for c in tokens(t))+DIRECT['X']

def expand(rules):
    s=['0','1']
    for a,b in rules:
        s.append(s[a]+s[b])
    return s[-1]


def text_table(rows):
    return str(len(rows))+'\n'+''.join(" ".join(str(x) for e in r for x in e)+'\n' for r in rows)


def binary_step(rows,limit,stop=None,span=1200000):
    state=head=0
    tape=set()
    for i in range(limit):
        if state==-1 or state==stop:
            return i,head,state,tape
        b,d,state=rows[state][int(head in tape)]
        if b: tape.add(head)
        else: tape.discard(head)
        head+=1 if d=="R" else -1
        if abs(head)>span:
            raise ValueError("span")
    return None,head,state,tape


def tm(name):
    rows = []
    for line in (HERE / name).read_text().splitlines():
        i, *ops = line.split()
        assert int(i) == len(rows) and len(ops) == 2
        rows.append([(int(a[0]), a[1], -1 if a[2:] == 'H' else int(a[2:]))
                     for a in ops])
    assert all(b in (0,1) and d in 'LR' and -1 <= q < len(rows)
               for row in rows for b,d,q in row)
    return rows

def code(s):
    return [b for a in s for b in CODE[a]]

def logical():
    aliases = {'GO_R_END':'B', 'SHL_DOT':'CZ_W0', 'CZ_W1':'CZ_C1'}
    label = lambda t: aliases.get(t,t)
    raw = {}
    for line in (CERT / "reference.txt").read_text().splitlines():
        q, *cols = line.split()
        assert len(cols) == 4
        for letter, op in zip(".01#", cols):
            if op != "-":
                assert q+" "+letter not in raw
                raw[q+" "+letter] = (op[0], op[1], op[2:])
    table = {}
    side = {}
    for name,(b,d,t) in raw.items():
        q,a = name.split()
        q,t = label(q),label(t)
        assert table.setdefault((q,a),(b,d,t)) == (b,d,t)
        if t != 'HALT':
            assert side.setdefault(t,d) == d
    return table,side

def test_windows(receiver,ports):
    raw,side = logical()
    used,used4 = set(),set()
    cases = {}
    for line in (CERT / 'windows.txt').read_text().splitlines():
        q,s,at,answer,d,t = line.split()
        key = q,s
        assert key not in cases and len(answer)==len(s)>0 and d in 'LR'
        at = int(at)
        assert 0 <= at < len(s)*2 and (at%2==1)==(side[q]=='L')
        if t!='HALT':
            assert t in ports and side[t]==d
        # Start at the designated logical cell. Stay inside until the exit.
        u,x,v = list(s),at//2,q
        for j in range(1,65):
            used4.add((v,u[x]))
            u[x],direction,v = raw[v,u[x]]
            x += 1 if direction=='R' else -1
            if v=='HALT' or not 0 <= x < len(s):
                break
        else:
            raise AssertionError(('logical time',key))
        assert v==t and ''.join(u)==answer and x==(-1 if d=='L' else len(s)), key
        # The binary machine may use an entirely different internal path.
        w,x,p = code(s),at,ports[q]
        for k in range(1,81):
            used.add((p,w[x]))
            w[x],direction,p = receiver[p][w[x]]
            x += 1 if direction=='R' else -1
            if p<0 or not 0 <= x < len(w):
                break
        else:
            raise AssertionError(('binary time',key))
        assert p == (-1 if t=='HALT' else ports[t]),key
        if p>=0:
            assert w==code(answer) and x==(-1 if d=='L' else len(w)), key
        cases[key] = (at//2,answer,d,t,k)
    assert len(cases) == 68
    assert {q for q,s in cases} == set(ports)
    print(f'{len(cases)} windows, up to {max(v[4] for v in cases.values())} binary steps, '
          f'{len(used)} binary entries. Covered {len(used4)} four-symbol entries after aliases.')
    return cases

def blank():
    n,x,q = map(int,(CERT/'boot.txt').read_text().split())
    ports = {}
    for line in (CERT/'ports.txt').read_text().splitlines():
        name,j = line.split()
        assert name not in ports
        ports[name] = int(j)
    table = tm('machine.tm')
    assert len(table) == 208 and all(0<=p<len(table) for p in ports.values())
    assert q==ports['D0']
    assert text_table(table)==(CERT/'machine.tbl').read_text()
    cp = parse((HERE/'program.lam').read_text())
    for _ in range(3):
        cp = inline(cp)
    grammar = []
    for line in (CERT/'grammar.txt').read_text().splitlines():
        j,l,r = map(int,line.split())
        assert j==len(grammar)+2 and 0<=l<j and 0<=r<j
        assert len(grammar) < 133
        grammar.append((l,r))
    bits = code(direct(cp))
    assert ''.join(map(str,bits[1::2]))=='0'+expand(grammar)[:-1]
    assert (len(table), n, x, q, len(bits), len(grammar)) == (208, 10980963, 7, 157, 4632, 133)
    assert hashlib.sha256((HERE/'machine.tm').read_bytes()).hexdigest() == SHA256
    # Running exactly n steps allows earlier visits to the entry state.
    stopped,head,state,live = binary_step(table,n)
    assert stopped is None and state==q and head==x
    assert live == {x+i for i,b in enumerate(bits) if b}
    print('SHA256',hashlib.sha256((HERE/'machine.tm').read_bytes()).hexdigest())
    print(f'{len(table)} states. After {n:,} steps: '
          f'head={x}, state={q}, full tape matches {len(bits)} specified bits and zeros elsewhere.')
    return table,ports

def main():
    small,ports = blank()
    test_windows(small,ports)
    print('Finite checks passed. Window coverage and termination are proved separately.')

if __name__ == '__main__':
    main()
