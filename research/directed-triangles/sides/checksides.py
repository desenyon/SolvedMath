"""Independent finite tests, outside the Lean proof.

Anchor a chordless directed 4-cycle. Sort the other vertices by their
incidences to it. Store sets of possible orientations of the remaining
pairs as Python integer bit sets. No external packages are needed.
"""
from itertools import product, combinations, combinations_with_replacement
from collections import Counter,defaultdict
from functools import lru_cache

def transpose(G):
    return [{i for i,row in enumerate(G) if j in row} for j in range(len(G))]

def legal(G):
    I=transpose(G)
    n=len(G)
    V=range(n)
    return (all(len(G[i])>=2 and len(I[i])>=2 and len(G[i])+len(I[i])<=n-3 for i in V)
        and all(i not in G[i] and not I[i]&G[i] for i in V)
        and all(not G[j]&I[i] and any(G[k]&I[i] for k in G[j]) for i in V for j in G[i])
        and all(i==j or j in G[i]|I[i] or G[i]&I[j] for i in V for j in V))

def four(G):
    for H in (G,transpose(G)):
        for s in combinations(range(len(G)),4):
            if all(not H[a]&H[b] for a,b in combinations(s,2)):
                return False
    return True

def extra_graphs(m):
    pairs=list(combinations(range(m),2))
    for t in product((-1,0,1),repeat=len(pairs)):
        H=[set() for _ in range(m)]
        for (i,j),s in zip(pairs,t):
            if s==1:
                H[i].add(j)
            elif s==-1:
                H[j].add(i)
        if not any(i in H[k] for i,row in enumerate(H) for j in row for k in H[j]):
            yield H

def anchors(m):
    # +1 means the anchor sends to this extra vertex, -1 the reverse.
    patterns=[a for a in product((-1,0,1),repeat=4)
              if not any(a[i]==-1 and a[(i+1)%4]==1 for i in range(4))]
    code=[sum(1<<(3*i+s+1) for i,s in enumerate(a)) for a in patterns]
    for ids in combinations_with_replacement(range(len(patterns)),m):
        occupied=0
        for j in ids:
            occupied |= code[j]
        # Each anchor already has one outgoing, one incoming, one neutral.
        if occupied!=4095:
            continue
        yield tuple(patterns[j] for j in ids)

def enumerate_order(n):
    assert n in (8,9)
    m=n-4
    R=range(m)
    Hs=list(extra_graphs(m))
    masks=defaultdict(int)
    for k,H in enumerate(Hs):
        I=transpose(H)
        bit=1<<k
        for i in R:
            for j in H[i]:
                masks['edge',i,j]|=bit
            for j in R:
                if H[i]&I[j]:
                    masks['path',i,j]|=bit
            d,e=len(H[i]),len(I[i])
            masks['deg',i,d,e]|=bit
    full=(1<<len(Hs))-1
    @lru_cache(None)
    def degree(i,d,e):
        b=0
        for p in R:
            for q in R:
                if d+p>=2 and e+q>=2 and d+e+p+q<=n-3:
                    b|=masks['deg',i,p,q]
        return b
    @lru_cache(None)
    def pair(i,j,p,q):
        # p/q denote existing two-step paths via an anchor, i to j and back.
        a,b=masks['edge',i,j],masks['edge',j,i]
        none=full^(a|b)
        if not p:
            none&=masks['path',i,j]
        if not q:
            none&=masks['path',j,i]
        return (0 if q else a)|(0 if p else b)|none
    @lru_cache(None)
    def compatible(a,b):
        return any(i==-1 and j==1 for i,j in zip(a,b))
    def needed(i,col):
        # Nonadjacent extra i and anchor v need paths in both directions.
        # The only intermediate anchors can be v-1 and v+1 respectively.
        b=full
        for v in range(4):
            if col[i][v]!=0:
                continue
            if col[i][(v-1)%4]!=-1:
                z=0
                for j in R:
                    if col[j][v]==-1:
                        z|=masks['edge',i,j]
                b&=z
            if col[i][(v+1)%4]!=1:
                z=0
                for j in R:
                    if col[j][v]==1:
                        z|=masks['edge',j,i]
                b&=z
        return b
    count=Counter()
    survivors=[]
    IJ=list(combinations(R,2))
    for L in anchors(m):
        count['incidences']+=1
        b=full
        for i in R:
            b&=degree(i,L[i].count(-1),L[i].count(1))
            if not b:break
        if not b:continue
        for i,j in IJ:
            b&=pair(i,j,compatible(L[i],L[j]),compatible(L[j],L[i]))
            if not b:break
        if not b:continue
        for i in R:
            b&=needed(i,L)
            if not b:break
        while b:
            bit=b&-b
            b^=bit
            H=Hs[bit.bit_length()-1]
            G=[{1},{2},{3},{0}]+[{j+4 for j in row} for row in H]
            for i,row in enumerate(L):
                for v,s in enumerate(row):
                    if s==1:G[v].add(i+4)
                    if s==-1:G[i+4].add(v)
            count['completions']+=1
            if not legal(G):continue
            count['squares']+=1
            is_four=four(G)
            is_seven=seven(G)
            if is_four:
                count['four']+=1
                survivors.append(G)
            if is_seven:
                count['seven']+=1
            assert not (is_four and is_seven)
    print('Order',n,'extra graphs',len(Hs),'counts',dict(count),flush=True)
    return survivors

def witness(G,k):
    # The negative indicator of a k-set must have at least one
    # negative image entry, for both forward and reverse orientations.
    V=range(len(G))
    for rev,H in enumerate((G,transpose(G))):
        for T in combinations(V,k):
            S=set(T)
            image=[k-3*len(row&S)-int(i in S) for i,row in enumerate(H)]
            if min(image)>=0:
                w=[-int(i in S) for i in V]
                assert min(w)<0
                assert image==[3*sum(w[j] for j in row)+w[i]-sum(w) for i,row in enumerate(H)]
                return ('reverse' if rev else 'forward',T,image)

def seven(G):
    for H in (G,transpose(G)):
        for S in map(set,combinations(range(len(G)),7)):
            if all(len(row&S)<=2 for row in H):
                return False
    return True

def triple(G):
    I=transpose(G)
    for T in combinations(range(len(G)),3):
        if all(not G[i]&set(T) for i in T):
            for H in (G,I):
                if not any(H[a]&H[b] for a,b in combinations(T,2)):
                    return False
    return True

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


def classes(Gs):
    reps=[]
    for G in Gs:
        if not any(isomorphic(G,H) for H in reps):
            reps.append(G)
    return reps

def finite_limit():
    # The 4- and 7-set tests both hold beyond the searched orders.
    n=11
    V=range(n)
    G=[{(v+i)%n for i in (1,2,4)} for v in V]
    assert legal(G) and triple(G) and four(G) and seven(G)
    assert witness(G,4) is None and witness(G,7) is None
    assert all(any(i not in G[j] and j not in G[i] for i,j in combinations(row,2))
               for row in G+transpose(G))
    assert all(3*len(row)+1-n==-1 for row in G)
    print('Order 11 with steps 1,2,4 passes both subset tests. M on the constant -1 is +1.')


if __name__=='__main__':
    assert not enumerate_order(8)
    Gs=enumerate_order(9)
    assert len(Gs)==546
    assert all(witness(G,7) for G in Gs)
    reps=classes(Gs)
    keep=[G for G in Gs if triple(G)]
    print('Order 9 four-set survivors',len(Gs),'classes',len(reps))
    print('Also passing independent triples',len(keep),'classes',len(classes(keep)))
    for G in reps:
        print('Arcs',list(map(sorted,G)),'triple',triple(G),'seven-set test',witness(G,7))
    finite_limit()
