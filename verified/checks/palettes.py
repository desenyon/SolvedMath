"""Check ranks, word counts and cube colorings independently. Python 3.10+."""
from fractions import Fraction as F
from math import factorial,comb,isqrt,prod
from itertools import product,permutations

def ranks():
    for q in range(2,9):
        # Color 0 is the one being revealed. Edge has color 1.
        counts=[0]*(q+1)
        for order in permutations(range(q)):
            r=q-order.index(0)
            if order.index(1)>order.index(0): counts[r]+=1
        p=sum(F(counts[r],r*factorial(q)) for r in range(1,q+1))
        H=sum(F(1,i) for i in range(1,q+1))
        assert p==(q-H)/(q*(q-1))
    print('Random ranks, all orders for q = 2 through 8 passed')

def penalties():
    # Exact enumeration of possible colors of the edges incident to i,
    # with a separately chosen missing count at each opposite endpoint.
    tests=0
    for q,k in [(2,3),(3,2),(4,2),(5,1)]:
        perms=list(permutations(range(q)))
        H=sum(F(1,i) for i in range(1,q+1))
        factor=(q-H)/(k*q*(q-1))
        for a in product(range(k+1),repeat=q):
            if not a[0]: continue
            for b in range(q):
                if not a[b]: continue
                # delta of color 0 at the far end is at most k-1 if b=0.
                for delta in range(k+1-int(b==0)):
                    total=F()
                    for order in perms:
                        left=order[order.index(0):]
                        if b in left:
                            total+=F(a[0]*delta,2*k*sum(a[c] for c in left))
                    assert total/len(perms)>=factor*F(a[0]*delta,2*k)
                    tests+=1
    print('Directed incidence penalty tests passed',tests)

def lower():
    tests=0
    for q in range(2,10):
        for k in range(1,9):
            # Polynomial convolution with exact integer coefficients.
            counts=[1]
            for _ in range(q):
                a=[0]*(len(counts)+k)
                for i,v in enumerate(counts):
                    for j in range(k+1):
                        a[i+j]+=v*comb(i+j,j)
                counts=a
            Q=q*k
            assert counts[-1]==factorial(Q)//factorial(k)**q
            s=isqrt(q)
            distinct=comb(q,s)*factorial(Q-s)*k**s//factorial(k)**q
            assert counts[Q-s]>=distinct
            assert distinct*q**s>=counts[Q]*comb(q,s)
            terms=[F(comb(j+q-1,q-1)**2,q**j) for j in range(100)]
            assert terms[isqrt(q-1)+1]==max(terms)
            tests+=1
    print('Incidence polynomial and deficit tests passed',tests)

def cubes():
    """Enumerate simple cube graphs by bit flips, independently of the Lean recursion."""
    tests=0
    for d in range(4):
        n=1<<d
        edges=[(v,v^(1<<j)) for v in range(n) for j in range(d) if not (v>>j)&1]
        m=len(edges)
        assert 2*m==d*n and len(set(edges))==m
        incident=[[e for e,pair in enumerate(edges) if v in pair] for v in range(n)]
        assert all(len(row)==d for row in incident)
        for q in (2,3):
            colors=range(q)
            def peak(word):
                return max(word.count(c) for c in colors)
            table={w:peak(w) for w in product(colors,repeat=d)}
            hist=[0]*(d+1)
            for x in product(colors,repeat=m):
                hist[max(table[tuple(x[e] for e in row)] for row in incident)]+=1
            assert sum(hist)==q**m
            for k in range(1, max(1,d)+1):
                W=sum(t<=k for t in table.values())
                Z=sum(hist[:k+1])
                assert W**n<=q**m*Z
                if (d,q,k)==(3,3,1):assert Z==24
                if (d,q,k)==(3,2,2):assert Z==450
                tests+=1
    print('Direct hypercube coloring tests passed',tests)


if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    ranks()
    penalties()
    lower()
    cubes()
