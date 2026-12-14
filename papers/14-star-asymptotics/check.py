"""Verify the random-order and factorial steps independently. Python 3.10+."""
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

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Enable assertions')
    ranks()
    penalties()
    lower()
