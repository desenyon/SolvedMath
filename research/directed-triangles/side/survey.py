from itertools import product, combinations,permutations
from scipy.optimize import linprog
import numpy as np
from collections import Counter

def canonical(n):
    V=range(n)
    pairs=tuple(combinations(V,2))
    seen=set()
    cnt=Counter()
    for word in product((0,1,2),repeat=len(pairs)):
        if word in seen:continue
        E={(i,j) if t==1 else (j,i) for (i,j),t in zip(pairs,word) if t}
        if any((j,k) in E and (k,i) in E for (i,j) in E for k in V):continue
        for P in permutations(V):
            seen.add(tuple(1 if (P[i],P[j]) in E else 2 if (P[j],P[i]) in E else 0 for i,j in pairs))
        cnt['triangle-free']+=1
        O=[{j for j in V if (i,j) in E} for i in V]
        sinks={i for i in V if not O[i]}
        outer={i for i in V if i not in sinks and not O[i]&sinks}
        if sinks and len(outer)<2:continue
        cnt['escape']+=1
        if max(sum(i in row for row in O) for i in V)<2:continue
        cnt['fork']+=1
        yield O
    print('Counts',cnt,flush=True)

def label(O):
    return ','.join(''.join(map(str,sorted(row))) or '-' for row in O)
def graph(tag):
    return [set() if row=='-' else set(map(int,row)) for row in tag.split(',')]

def assignments(O):
    V=range(len(O))
    for w in product((-1,0,1),repeat=len(O)):
        C={i for i in V if w[i]==1}
        H={i for i in V if w[i]==-1}
        if any(O[j]&H for j in C):continue
        yield C,H

def build(O):
    n=len(O)
    V=set(range(n))
    I=[{j for j in V if i in O[j]} for i in V]
    subsets=[set(i for i in V if t>>i&1) for t in range(2**n)]
    cells=list(assignments(O))
    dim=2+n+len(cells)
    unit=np.eye(dim,dtype=int)
    a,s=unit[:2];z=unit[2:2+n];P=unit[2+n:]
    Z=sum(z);r=s+4*a
    def mass(S):return sum((z[i] for i in S),start=0*a)
    def reg(f):return np.array([0]*(2+n)+[int(bool(f(c,h))) for c,h in cells])
    eq=[5*sum(P)-5*Z-(2*s+a)]
    names=[]
    le=[]
    def add(c,*key):le.append(c);names.append(key)
    F=reg(lambda c,h:c)
    add(r-Z,'r')
    add(r-2*F,'sources')
    for i in V:
        eq.append(3*reg(lambda c,h:i not in h)-(s-Z+z[i]+3*mass(O[i])))
        add(a-2*z[i],'half',i)
        add(a-2*reg(lambda c,h:i in h),'column',i)
    for D in subsets:
        G=reg(lambda c,h:not D<=h)
        C=reg(lambda c,h:c&D)
        J=reg(lambda c,h:c or not D<=h)
        B=F-C
        add(4*r+s-4*J-6*B,'joint',D)
        add(r-3*mass(D)-2*reg(lambda c,h:c-D),'partial',D)
        if len(D)==1:
            i=next(iter(D))
            add(r+3*C+2*mass(O[i])-2*G-3*mass(V-({i}|I[i])),'block',i)
    A=np.array(le+eq+[-e for e in eq])
    names=names+[('level',i-1) for i in range(n+1)]+[('neg',i-1) for i in range(n+1)]
    return A,names,cells,Z
