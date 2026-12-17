"""Exact auxiliary diagnostics. Nothing here is an input to a Lean proof."""
from collections import Counter
from itertools import combinations,product

def transpose(G):
    return [{i for i,row in enumerate(G) if j in row} for j in range(len(G))]

def saturated(G):
    return all(i==j or j in row or i in G[j] or any(j in G[k] for k in row)
               for i,row in enumerate(G) for j in range(len(G)))

def strong(G):
    for H in [G,transpose(G)]:
        reached={0}
        for _ in H:
            reached.update(set().union(*(H[i] for i in reached)))
        if len(reached)!=len(G):
            return False
    return True

def directed(G):
    return all(i not in row and all(i not in G[j] and all(i not in G[k] for k in G[j])
                                   for j in row) for i,row in enumerate(G))

def append(G,inc,out):
    return [row | {len(G)} if i in inc else row for i,row in enumerate(G)]+[out]

# Anchor a directed four-cycle in a strong saturated graph. Order all
# other vertices by their relations with that cycle. Equal types may repeat.
def cores(h):
    cycle=[{1},{2},{3},{0}]
    def choices(n):
        return [(a,{i for i,t in enumerate(a) if t==1},{i for i,t in enumerate(a) if t==-1})
                for a in product([-1,0,1],repeat=n)]
    first=[(a,b,c) for a,b,c in choices(4) if all(not (cycle[i]&b) for i in c)]
    rest={i:[({j+4 for j in b},{j+4 for j in c}) for _,b,c in choices(i-4)]
          for i in range(4,h)}
    def recurse(G,start):
        n=len(G)
        if n==h:
            if saturated(G) and strong(G):
                assert directed(G)
                yield G
            return
        ni,no=set(),set()
        if n==h-1:
            for i,row in enumerate(G):
                for j in range(n):
                    if i!=j and j not in row and i not in G[j] and not any(j in G[k] for k in row):
                        ni.add(i)
                        no.add(j)
            if ni&no:
                return
        for a in range(start,len(first)):
            _,b,c=first[a]
            if any(i<4 and i not in b for i in ni) or any(i<4 and i not in c for i in no):
                continue
            for d,e in rest[n]:
                inc,out=b|d,c|e
                if ni<=inc and no<=out and all(not (G[i]&inc) for i in out):
                    yield from recurse(append(G,inc,out),a)
    yield from recurse(cycle,0)

def four(G,I):
    # A four-set with no common sender for any pair, in either direction.
    for H in (I,G):
        for s in combinations(range(len(G)),4):
            if all(not H[a]&H[b] for a,b in combinations(s,2)):
                return False
    return True

def squares(G,I):
    return all(any(G[k]&I[i] for k in G[j]) for i,row in enumerate(G) for j in row)


def coeff(G):
    return [[3*int(j in row)+int(i==j)-1 for j in range(len(G))]
            for i,row in enumerate(G)]

def mul(M,w):
    return [sum(a*b for a,b in zip(row,w)) for row in M]

def exact_test(G):
    # Gauss-Jordan with integer operations throughout, on [M | 1].
    # A null vector works at singularity. Otherwise solve M w = c 1.
    from math import gcd,lcm
    M=coeff(G)
    n=len(G)
    A=[row+[1] for row in M]
    piv=[]
    for j in range(n):
        m=len(piv)
        k=next((k for k in range(m,n) if A[k][j]),None)
        if k is None:
            continue
        A[m],A[k]=A[k],A[m]
        for k in range(n):
            if k!=m and A[k][j]:
                t=[A[m][j]*x-A[k][j]*y for x,y in zip(A[k],A[m])]
                d=gcd(*t) or 1
                A[k]=[x//d for x in t]
        piv.append(j)
    d=lcm(*(A[i][j] for i,j in enumerate(piv)))
    w=[0]*n
    if len(piv)<n:
        j=next(k for k in range(n) if k not in piv)
        w[j]=-d
        for i,k in enumerate(piv):
            w[k]=A[i][j]*(d//A[i][k])
        a=0
    else:
        a=d
        w=[A[i][n]*(d//A[i][i]) for i in range(n)]
    assert min(w)<0 and mul(M,w)==[a]*n
    return ('kernel' if not a else 'positive output'),w,a

def vector_tests():
    # Exercise the boundary inequality on proper outgoing sets, including
    # zero weights. Test the score identity with simultaneous discounts.
    G=[{1,6},{2,6},{3,6},{0,5},{0,1,2},{0,1,4},{7},{3,4,5}]
    I=transpose(G)
    M=coeff(G)
    assert directed(G) and saturated(G) and four(G,I) and squares(G,I)
    V=range(len(G))
    E=[[int(j in G[i])-int(j!=i and j not in G[i]|I[i]) for j in V] for i in V]
    D=[[sum(E[i][k] for k in I[j]) for j in V] for i in V]
    count=0
    for p in product(range(3),repeat=len(G)):
        W=sum(p)
        gain=mul(M,p)
        a=min(gain)
        assert 4*sum(x*x for x in p)+5*sum(x*t for x,t in zip(p,gain))+3*a*W<=W*W
        for i in V:
            O=sum(p[k] for k in G[i])
            N=W-O-p[i]-sum(p[k] for k in I[i])
            assert W+min(gain[j] for j in G[i])<=O+3*N
        b=p[1:]+p[:1]
        w=[5*p[i]-sum(b[j] for j in G[i]) for i in V]
        assert mul(E,w)==[5*x-y for x,y in zip(mul(E,p),mul(D,b))]
        count+=1
    print('Independent moment, local expansion and joint score tests',count)

def single_search(n):
    C=Counter()
    h=n-2
    V=set(range(h))
    for H in cores(h):
        C['cores']+=1
        J=transpose(H)
        # With x -> y and endpoints removed, put U=N_x and L=I_x.
        # An outdegree-one vertex of H must send to x. An indegree-one
        # vertex of H must receive from y.
        U={i for i in V if len(J[i])==1}
        L={i for i in V if len(H[i])==1}
        if U&L:
            continue
        free=sorted(V-U-L)
        for k in range(max(0,2-len(U)),min(len(free),h-2-len(U))+1):
            for other in combinations(free,k):
                N=U|set(other)
                G=append(H,V-N,set())
                G=append(G,{h},N)
                I=transpose(G)
                C['extensions']+=1
                if any(len(G[i])+len(I[i])>n-3 for i in V) or not saturated(G) or not squares(G,I):
                    continue
                C['paths and squares']+=1
                assert directed(G)
                if four(G,I):
                    C['four test']+=1
                    kind,w,a=exact_test(G)
                    C[kind]+=1
                    if C['four test']==1:
                        print('Example passing four test',n,list(map(sorted,G)), 'w',w,'constant output',a)
    assert C['four test']==C['kernel']+C['positive output']
    print('Order',n,*(f'{k}={C[k]}' for k in ('cores','extensions','paths and squares','four test','kernel','positive output')),flush=True)

def isomorphic(G,H):
    I,J=transpose(G),transpose(H)
    V=range(len(G))
    domains=[[j for j in V if (len(G[i]),len(I[i]))==(len(H[j]),len(J[j]))] for i in V]
    order=sorted(V,key=lambda i:len(domains[i]))
    f={}
    def search(k):
        if k==len(G):
            return True
        i=order[k]
        for j in domains[i]:
            if j in f.values() or any((a in G[i])!=(b in H[j]) or (i in G[a])!=(j in H[b])
                                         for a,b in f.items()):
                continue
            f[i]=j
            if search(k+1):
                return True
            del f[i]
        return False
    return search(0)

def all_eight():
    counts=Counter()
    reps=[]
    for G in cores(8):
        counts['anchored']+=1
        I=transpose(G)
        if any(len(G[i])+len(I[i])>5 for i in range(8)):
            continue
        counts['neutrals']+=1
        if not squares(G,I):
            continue
        counts['squares']+=1
        if any(sum(len(row)==1 for row in H)>1 for H in (G,I)):
            continue
        counts['single bound']+=1
        if not four(G,I):
            continue
        counts['four']+=1
        assert any(len(row)==1 for row in G)
        exact_test(G)
        if not any(isomorphic(G,H) for H in reps):
            reps.append(G)
    print('All branches at order 8',dict(counts),'isomorphism classes',len(reps))
    for G in reps:
        M=coeff(G)
        w=next(w for v in ((-1,0,1),(0,1,2),(0,1,2,3)) for w in product(v,repeat=8)
               if min(w)<0 and min(mul(M,w))>=0 or max(w)>0 and max(mul(M,w))<=0)
        if max(mul(M,w))<=0 and max(w)>0:
            w=tuple(-x for x in w)
        assert min(w)<0 and min(mul(M,w))>=0
        print('Representative',list(map(sorted,G)),'signed witness',w,'image',mul(M,w))

if __name__=='__main__':
    vector_tests()
    all_eight()
    for n in (8,9,10):
        single_search(n)
