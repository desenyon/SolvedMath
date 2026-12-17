"""Check integer certificates for the 5-vertex relaxation. No optimizer or third-party code."""
from itertools import combinations, permutations, product
from collections import Counter
from pathlib import Path
import json
if not __debug__:raise RuntimeError('Run with assertions enabled')

V=frozenset(range(5))
pairs=tuple(combinations(range(5),2))
def edges(tag):
    return frozenset((i,int(x)) for i,row in enumerate(tag.split(',')) for x in row if x!='-')
def covered(proofs):
    all_graphs=set()
    for tag in proofs:
        e=edges(tag)
        assert len(tag.split(','))==5 and all(i in V and j in V and i!=j and (j,i) not in e for i,j in e)
        assert e not in all_graphs
        for p in permutations(range(5)):all_graphs.add(frozenset((p[i],p[j]) for i,j in e))
    # Independent labeled enumeration. Never consult the search's orbit representatives.
    counts=Counter()
    for states in product(range(3),repeat=10):
        e=frozenset((i,j) if x==1 else (j,i) for (i,j),x in zip(pairs,states) if x)
        if any((j,k) in e and (k,i) in e for i,j in e for k in V):continue
        counts['triangle free']+=1
        sinks=V-{i for i,j in e}
        if sinks and len(V-sinks-{i for i,j in e if j in sinks})<2:continue
        counts['sink condition']+=1
        if len({j for i,j in e})==len(e):continue
        counts['internal fork']+=1
        assert e in all_graphs, ("missing diagram",sorted(e))
        all_graphs.remove(e)
    assert not all_graphs
    print('Labeled diagrams',dict(counts),'unlabeled survivors',len(proofs))
stats=Counter()
uses=Counter()
def verify(tag,proof):
    e=edges(tag)
    O=[{j for j in V if (i,j) in e} for i in V]
    def tree(node):
        if 'dual' in node:
            assert set(node)=={'dual'} and node['dual']
            for i,k in node['dual']:assert type(i)==type(k)==int and i>=0 and k>0
            stats['integer contradictions']+=1
            return
        D=set(node['D']);t=node['t']
        assert D and D<=V and sorted(D)==node['D'] and 1<=t<=len(D)
        assert len(node['cases'])==1+len(list(combinations(D,t)))
        stats['compression']+=1
        for child in node['cases']:tree(child)
    tree(proof)
    def inspect(a,s,unit,C,H):
        stats['columns']+=1
        r=s+4*a
        T=int(unit=='L');Z=int(unit in V)
        def z(D):return int(unit in D)
        def g(i):return int(T and i not in H)
        rows=[];tags=[]
        levels=[5*(T-Z)-2*s-a]
        for i in range(5):
            levels.append(3*g(i)-s+Z-z({i})-3*z(O[i]))
        for mask in range(32):
            D={i for i in V if mask & (1<<i)}
            J=T*int(bool(C) or not D<=H)
            B=int(bool(C) and not C&D)
            rows.extend((4*r+s-4*J-6*B,r-3*z(D)-2*int(bool(C-D))))
            tags.extend(('joint','partial'))
            if len(D)==1:
                i=next(iter(D))
                if not O[i]:
                    free={j for j in V-D if (j,i) not in e}
                    rows.append(r+3*int(i in C)-2*g(i)-3*z(free))
                    tags.append('sink')
        rows+=levels+[-x for x in levels];tags+=['identity']*(2*len(levels))
        def replay(node,stack):
            if 'dual' in node:
                total=sum(stack[j]*k for j,k in node['dual'])
                assert total>=a,(tag,unit,C,H,total)
                if a:
                    for j,k in node['dual']:uses[tags[j] if j<len(tags) else 'case']+=1
                return
            D=set(node['D']);t=node['t']
            keep=int(T and C<=D and len(C)<=t)
            common=int(keep and D<=H)
            costs=[3*common-keep]
            for R in combinations(sorted(D),t):
                costs.append(r-z(R)-2*(T-keep))
            for cut,child in zip(costs,node['cases'],strict=True):replay(child,stack+[cut])
        replay(proof,rows)
    for u in ['a','s',0,1,2,3,4]:inspect(int(u=='a'),int(u=='s'),u,set(),set())
    # No requirement of a nonempty incoming set. Enumerate all 243 ternary assignments.
    for status in product([-1,0,1],repeat=5):
        H={v for v in V if status[v]<0};C={v for v in V if status[v]>0}
        if any((i,j) in e for i in C for j in H):continue
        inspect(0,0,'L',C,H)
if __name__=='__main__':
    proofs=json.loads(Path(__file__).with_name('merge.json').read_text())
    covered(proofs)
    for tag,proof in proofs.items():verify(tag,proof)
    print('Checked',dict(stats))
    print('Nonzero terms by family',dict(uses))
    print('The separate Lean files check the graph reduction and all diagram proofs.')
