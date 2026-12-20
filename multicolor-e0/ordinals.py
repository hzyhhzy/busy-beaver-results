"""Independent finite checks on ordinal arithmetic, copying and pruning.

Ordinals below epsilon_0 are tuples of exponents in nonincreasing order.
Trees are tuples of children. In both cases a leaf is (). Here only the
canonical tuples are compared as ordinals.
"""
from itertools import product
from math import comb
import csv
import re
from verify import gap46, gap_encode, gap_physical, gap_logical, bits, column_digits, columns, forests, TM, HERE, load, tri12, tri13


def omega(alpha):
    return (alpha,)


def finite(n):
    return ((),)*n


def tower(k):
    v=finite(1)
    for _ in range(k):
        v=omega(v)
    return v


def fs(alpha, t):
    """One fundamental sequence step, exponent coefficients t+1."""
    e=alpha[-1]
    assert e
    return alpha[:-1]+((e[:-1],)*(t+1) if not e[-1] else omega(fs(e,t)))


def norm(a):
    return max([a.count(e) for e in a]+[norm(e) for e in a]+[0])


def show(alpha):
    result=[]
    i=0
    while i<len(alpha):
        e=alpha[i]
        j=i+1
        while j<len(alpha) and alpha[j]==e:
            j+=1
        if not e:
            term=str(j-i)
        else:
            term='w' if e==finite(1) else 'w^('+show(e)+')'
            if j-i>1:
                term+='*'+str(j-i)
        result.append(term)
        i=j
    return '+'.join(result) or '0'


def value(forest):
    return tuple(sorted((value(x) for x in forest),reverse=True))


def normal(forest):
    return forest==value(forest)


def read_pre(seq):
    stack=[]
    roots=[]
    for d in seq:
        assert 0<=d<=len(stack)
        stack=stack[:d]
        new=[]
        (stack[-1] if d else roots).append(new)
        stack.append(new)
    def freeze(x):
        return tuple(map(freeze,x))
    return freeze(roots)


def read_post(seq):
    def mirror(nodes):
        return tuple(mirror(node) for node in reversed(nodes))
    return mirror(read_pre(seq[::-1]))


def depths(nodes, preorder, level=0):
    s=[]
    for node in nodes:
        ds=depths(node,preorder,level+1)
        s.extend(([level]+ds) if preorder else (ds+[level]))
    return s


def prune(small, big):
    j=0
    for tree in big:
        if j<len(small) and prune(small[j],tree):
            j+=1
    return j==len(small)


def subtract_leaf(tree,t):
    # Returns the one-step replacement forest, in the source process.
    if not tree:
        return ()
    if not tree[-1]:
        return (tree[:-1],)*(t+1)
    return (tree[:-1]+subtract_leaf(tree[-1],t),)


def phi(nodes, extra):
    return tuple(tree+finite(extra) if not any(tree) else tree for tree in nodes)


def strip_path(seq):
    # Drop all postorder entries after the last leaf.
    p=len(seq)
    while p>=2 and seq[p-2]>seq[p-1]:
        p-=1
    return seq[:p]


def one_step(nodes,t,extra):
    before=phi(nodes,extra)
    after=phi(nodes[:-1]+subtract_leaf(nodes[-1],t),extra)
    pre=depths(before,True)
    post=depths(before,False)
    assert read_pre(pre)==read_post(post)==before
    if not nodes[-1]:
        assert after==before[:-1] and before[-1]==finite(extra)
        return
    k=pre[-1]
    assert k>=1
    # Determine the required parent block in preorder.
    a=len(pre)-2
    while pre[a]>=k:
        a-=1
    assert pre[a]==k-1
    base=pre[:a]+pre[a:-1]*(t+1)
    target=depths(after,True)
    pad=len(target)-len(base)
    assert pad in (0,extra)
    assert target==base+[1]*pad
    if pad:
        assert k==2 and a==len(pre)-2
    # Repeat the same test with postorder, using only adjacent digits.
    active=strip_path(post)
    assert active[-1]==k
    a=len(active)-1
    while a and active[a-1]>=k:
        a-=1
    base=active[:a]+(active[a:-1]+[k-1])*(t+1)
    target=depths(after,False)
    assert target==base+[1]*pad+list(range(k-2,-1,-1))
    assert len(target)<=len(pre)*(t+1)+extra
    assert (k>1 or base[-1]==0)
    if k>1:
        assert 0 not in (base+[1]*pad)[-t-1:]


def sample_proofs(max_size=7):
    shapes=[[]]
    count=0
    for n in range(1,max_size+1):
        shapes=[s+[d] for s in shapes for d in range(s[-1]+2 if s else 1)]
        assert len(shapes)==comb(2*n,n)//(n+1)
        for s in shapes:
            trees=read_pre(s)
            for t in (1,4,9):
                nxt=trees[:-1]+subtract_leaf(trees[-1],t)
                assert value(nxt)<value(trees)
                if len(trees)==1 and normal(trees):
                    a=trees[0]
                    expected=() if not a else (a[:-1],)*(t+1) if not a[-1] else (fs(a,t),)
                    assert nxt==expected
                if t>=4:
                    for extra in (3,4):
                        one_step(trees,t,extra)
                        count+=1
    print('Source projection tests',count)


def digit_value(ds):
    exps=[]
    i=0
    while i<len(ds):
        if ds[i]==0:
            exps.append(())
            i+=1
        else:
            j=i+1
            while j<len(ds) and ds[j]:
                j+=1
            exps.append(digit_value([v-1 for v in ds[i:j]]))
            i=j
    return tuple(sorted(exps,reverse=True))


def column_ranks():
    count=0
    for d in range(2,6):
        for raw in product(range(d+1),repeat=4):
            if not raw[-1]:
                continue
            ds=''.join(map(str,raw))
            rank=digit_value(raw)
            for gap in range(3*d+1):
                h=len(bits(d,raw))+gap
                z,_=column_digits(d,ds,h,0)
                assert digit_value(list(map(int,z)))<rank
                count+=1
    print('Column descent tests',count)


def gap_ranks():
    count=0
    for raw in product(range(3),repeat=5):
        if not raw[-1]:
            continue
        z='00'+bits(2,raw)
        rank=digit_value(raw)
        for extra in range(24):
            w=gap_encode(z)
            H=len(w)+extra
            u=z
            while True:
                w,K=gap_physical(w,H)
                u,H=gap_logical(u,H)
                assert K==H and w==gap_encode(u)
                if u=='00' or u[-1]=='1':
                    break
            ds=[u[i:i+2].count('1') for i in range(2,len(u),2)]
            assert u=='00'+bits(2,ds)
            assert digit_value(ds)<rank
            count+=1
    print('Variable length descent tests',count)


def compressed(tree, level=0):
    data=[]
    for child in tree:
        data.extend(compressed(child,level+1))
    if any(tree):
        assert data.pop()==level+1
    return data+[level]


def restore(body, level=0):
    """Invert a compressed tree where the last root symbol is implicit."""
    if not body:
        return ()
    assert min(body)>=level+1
    if max(body)>level+1:
        body=body+[level+1]
    start=0
    nodes=[]
    for j,c in enumerate(body):
        if c==level+1:
            nodes.append(restore(body[start:j],level+1))
            start=j+1
    assert start==len(body)
    return tuple(nodes)


def live(nodes):
    if not nodes:
        return []
    w=sum((compressed(tree) for tree in nodes),[])
    k=depths(nodes,True)[-1]
    while w[-1]<k:
        w.pop()
    assert w[-1]==k
    return w


def compressed_step(nodes,t,extra):
    before=phi(nodes,extra)
    if not nodes[-1]:
        assert compressed(before[-1])==[1]*extra+[0]
        return
    after=phi(nodes[:-1]+subtract_leaf(nodes[-1],t),extra)
    seq=live(before)
    k=seq[-1]
    j=len(seq)-1
    while j and seq[j-1]>=k:
        j-=1
    actual=seq[:j]+(seq[j:-1]+[k-1])*(t+1)
    if k>=2 and not any(after[-1]) and any(before[-1]):
        assert k==2 and j==len(seq)-1
        actual+=[1]*extra
    goal=live(after)
    assert actual[:len(goal)]==goal
    if k==1:
        w=seq[j:-1]
        assert len(w)>=extra or max(w)>=2
        assert actual==sum((compressed(tree) for tree in after),[])
    else:
        assert min(actual[-t-1:])>0


def compressed_tests():
    rows=[[0]]
    count=0
    for size in range(1,11):
        for ds in rows:
            forest=read_pre(ds)
            for tree in forest:
                assert restore(compressed(tree)[:-1])==tree
            for t,extra in ((4,3),(5,4)):
                compressed_step(forest,t,extra)
                count+=1
        if size<10:
            rows=[r+[k] for r in rows for k in range(r[-1]+2)]
    print('Compressed projection tests',count)


def latex(alpha):
    """Render the Cantor normal form read from a concrete machine's tree."""
    return re.sub(r'\^\{([0-9])\}',r'^\1',
                  show(alpha).replace('w',r'\omega').replace('(','{').replace(')','}'))


def ordinal_checks():
    # Parse the prefixes independently. In the last field, 1 drops the first
    # depth-1 child and 2 the first depth-2 child, using subtree deletion.
    labels={}
    W=lambda n: omega(finite(n))
    examples=[
        ('2'*11+'1'*13+'0',26, W(11)+finite(13),0),
        ('3333221333210',16, omega(W(4)+finite(2))+omega(W(3)+finite(1))+finite(1),0),
        ('2'*11+'0',13,W(11),0),
        ('2'*12+'120',16,W(12)+W(1),0),
        ('2'*10+'1'+'2'*6+'0',19,W(10)+W(6),0),
        ('12221210',9,W(3)+W(1)+finite(1),1),
        ('2'*22+'0',24,W(22),0),
        ('02110',5,W(1)+finite(2),0),
        ('2'*12+'1'+'2'*6+'0',21,W(12)+W(6),0),
        ('2330',6,omega(W(2)),2),
        ('0033100',6,omega(W(2))+finite(1),0),
    ]
    assert len(examples)+1==len(columns)
    for m,(prefix,size,expected,drop) in zip(columns,examples):
        ds=list(map(int,prefix.strip('0')))
        root=restore(ds)
        assert compressed(root)==ds+[0]
        assert len(depths((root,),False))==size and any(root)
        small=root if not drop else root[1:] if drop==1 else (root[0][1:],)
        assert prune((small,),(root,))
        assert normal((small,)) and value(small)==expected
        labels[m.name]=latex(expected)
        print(m.name,labels[m.name])
    tree=restore([2]*18+[1,2,2,2,1])
    assert compressed(tree)==[2]*18+[1,2,2,2,1,0]
    assert normal(tree) and len(depths((tree,),False))==25
    assert value(tree)==W(18)+W(3)+finite(1)
    labels[gap46.name]=latex(value(tree))
    print(gap46.name,show(value(tree)))
    assert columns[-2].name=='Join3x9' and columns[-1].name=='Tail3x7'
    assert compressed(restore([3,3]))==[3,3,0]
    assert value(restore([3,3]))==omega(W(2))
    assert value(restore([3,3,1]))==omega(W(2))+finite(1)
    beta=omega(W(2))
    for n in (4,10,100):
        assert fs(beta,n)==omega(W(1)*(n+1))
        assert fs(beta,n)+finite(1)<fs(beta,2*n)
        assert norm(fs(beta,n)+finite(1))<=2*n
    root=restore([2,2])
    assert normal((root,)*23) and value(root)==W(2)
    assert depths((root,)*23,False)==[2,2,1,0]*23
    assert compressed(root)*23==[2,2,0]*23
    labels['Tail3x7']=latex(value(root))
    print('Tail3x7',labels['Tail3x7'],'x23')
    for m,length in zip(forests,(29,7,15,10,5,22,13,17,37,25,22,61)):
        _,_,ds,_=m.boot
        ds=list(range(ds)) if type(ds) is int else list(ds)
        root=read_pre(ds[:ds.index(length-1)+1])[-1]
        # As tree encodings, an omega tower of height k has k+1 nested singleton tuples.
        path=tower(length-2)
        assert prune((path,),(root,))
        assert depths((path,),True)==list(range(length))
        assert value(path)==tower(length-2)
        labels[m.name]=r'\omega\uparrow\uparrow '+str(length-2)
        print(m.name,labels[m.name])
    for model,ds,k,seed in [(tri12,[*range(10),9,8],7,W(2)+finite(1)),
                            (tri13,[*range(12),10],9,W(1)+finite(1))]:
        root,=read_pre(ds)
        assert normal((root,))
        for _ in range(k):
            seed=omega(seed)
        assert value(root)==seed>tower(k+1)
        labels[model.name]=latex(value(root))
        print(model.name,labels[model.name])
    for t in (4,5,13):
        for d in range(2,12):
            root,=read_post([d]*(t+1)+list(range(d-1,-1,-1)))
            assert normal((root,)) and root==fs(tower(d),t)
    assert norm(W(2)+finite(3))==3
    return labels


def records(labels):
    # Compare every displayed lower bound to the calculated ordinal or to
    # the conclusion of the corresponding independent small-machine proof.
    special = {
        'Wiki7x3':r'f_{\omega+2}(f_{\omega+1}(f_{\omega}(f_5^4(10^{24}))))',
        'Wiki8x3':r'f_{\omega\cdot 2+1}(f_7(10^{24}))',
        'Return9x3':r'f_{\omega^2}(f_4(10^{24}))',
        'Wiki5x4':r'f_{\omega\cdot 2}(f_{\omega+1}(f_8^4(10^{24})))',
        'Delay4x5':r'f_{\omega+5}^{14}(f_{\omega+4}^{13}(10^{24}))',
        'Wiki3x6':r'f_{\omega+1}^{(2\uparrow\uparrow 65537)+1}(2^{(2\uparrow\uparrow 65537)-1}-3)',
        'Wiki2x8':r'f_{\omega}(3\cdot(2\uparrow^5 4)/2+2)',
        'Wiki2x9':r'f_{\omega+1}(3\uparrow^4 6)',
        'Wiki2x10':r'f_{\omega+1}^{2}(3\uparrow^4 6)',
    }
    with (HERE/'records.tsv').open(encoding='utf-8',newline='') as f:
        rows=list(csv.DictReader(f,delimiter='\t'))
    assert len(rows)==len({row['name'] for row in rows})==25
    seen=set()
    for row in rows:
        name=row['name']
        n,m=int(row['states']),int(row['colors'])
        assert (n,m) not in seen and name.endswith(f'{n}x{m}')
        seen.add((n,m))
        if name in special:
            expected=special[name]
        else:
            power='^{23}' if name=='Tail3x7' else ''
            arg='10^{24}'
            if name=='Join3x9':
                assert labels[name].endswith('+1')
                arg='f_{'+labels[name][:-2]+'}('+arg+')'
            expected='f_{'+labels[name]+'}'+power+'('+arg+')'
        assert row['bound_tex']==expected, (name,expected,row['bound_tex'])
        assert row['machine']==(HERE/(name+'.txt')).read_text().strip()
        tm=TM(load(name))
        tm.run(20000)
        covered={c for q,c in tm.used}
        assert {q for q,c in tm.used}=={chr(65+i) for i in range(n)}
        if name=='Wiki2x10':
            # Symbol 9 first appears after both enormous initial batches of
            # 8s. See two-state.zh-CN.md, section 3, for reachability.
            assert covered==set(range(9))
            tail=TM(load(name),'B',2,[5,1])
            for _ in range(100):
                tail.step()
                if tail.q=='B' and tail.i==5 and tail.t.get(0)==9:
                    break
            tail.expect('B',5,[9,1,1,1,1],0)
            for _ in range(100):
                if tail.q=='Z':
                    break
                tail.step()
            assert tail.q=='Z' and ('B',9) in tail.used
            covered.update(c for q,c in tail.used)
        assert covered==set(range(m)), name
    print('Checked formulas and tables for',len(rows),'rows (2x10 uses a late-phase rule).')


def constants():
    assert 9*7**113>6**113*(18*114)**2
    assert 6*5**170>4**170*144*171**2
    assert 4*11**400>10**400*(30*401)**2
    assert 9*10**500>9**500*(24*501)**2
    for d in range(2,48):
        assert 2**(1000*d)>(12006*d**3)**2
        assert (2*d+1)**(2*d)>=2*(2*d)**(2*d)
    print('Integer cutoffs checked.')


if __name__=='__main__':
    constants()
    records(ordinal_checks())
    sample_proofs()
    compressed_tests()
    column_ranks()
    gap_ranks()
