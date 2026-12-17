"""Exact sanity checks for replacement and threshold summation.
The graph examples below are ordinary triangle-free orientations.
The checks do not assume the existence of a weighted obstruction.
"""
from itertools import combinations,product

def oriented(V):
    pairs=tuple(combinations(V,2))
    for w in product(range(3),repeat=len(pairs)):
        E={(u,v) if t==1 else (v,u) for t,(u,v) in zip(w,pairs) if t}
        if free(E):yield E

def free(E):
    return not any((j,i) in E or any((j,k) in E and (k,i) in E for k in vertices)
                   for i,j in E)

def surplus(E,V,w,i):
    return 3*sum(w[j] for j in V if (i,j) in E)+w[i]-sum(w[j] for j in V)

def replace(E,S,A,M):
    return ({(i,j) for i,j in E if i in S and j in S}
            |{(i,4) for i in A}|{(4,j) for j in M})

vertices=set(range(5))
base=set(range(4))
counts=[0,0,0]
for E in oriented(range(4)):
    counts[0]+=1
    for pattern in product(range(3),repeat=4):
        A={i for i,t in enumerate(pattern) if t==1}
        M={i for i,t in enumerate(pattern) if t==2}
        cut=not any((i,j) in E for i in M for j in A)
        assert free(replace(E,base,A,M))==cut
        counts[1]+=1
    for n in range(2,5):
        for b in combinations(base,n):
            B=set(b);S=base-B
            A={i for i in S if any((i,j) in E for j in B)}
            M={j for j in S if all((i,j) in E for i in B)}
            G=replace(E,S,A,M)
            assert free(G) and not A&M
            for w in ((1,1,1,1),(1,3,5,7),(8,3,1,2),(7,2,5,3)):
                extended=(*w,sum(w[i] for i in B))
                for i in S:
                    assert surplus(G,S|{4},extended,i)>=surplus(E,base,w,i)
                assert surplus(G,S|{4},extended,4)==3*sum(w[i] for i in M)-sum(w[i] for i in S)
                counts[2]+=1
print('Four-vertex orientations, replacement checks and weighted mergers',counts)

tested=passed=0
for p in product((1,2,4),repeat=3):
    for f in product(range(5),repeat=3):
        for b in range(12):
            tail=[sum(v for v,c in zip(p,f) if c>k) for k in range(b)]
            cap=sum(v*min(c,b) for v,c in zip(p,f))
            assert sum(tail)==cap
            if all(b<=k+2*t for k,t in enumerate(tail)):
                assert b*(b+1)<=4*cap
                passed+=1
            tested+=1
print('Threshold identities and lower-bound checks',tested,passed)
for p,q in product(range(64),repeat=2):
    assert p+3*max(0,q-p)-(q-p)==max(p,q)+abs(p-q)
print('Pair spread identities',64**2)
