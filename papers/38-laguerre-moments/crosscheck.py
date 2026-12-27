"""Independent exact arithmetic tests. No proof step uses this program."""
from fractions import Fraction as Q
from functools import reduce
from itertools import combinations_with_replacement
from math import comb, factorial as f, prod
from collections import Counter

def mul(a,b):
    out = [0]*(len(a)+len(b)-1)
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            out[i+j] += x*y
    return out

def laguerre_power(m,k,a,b):
    p = [Q(comb(k,i)*a**(k-i)*b**i,f(i)) for i in range(k+1)]
    h = reduce(mul,[p]*m,[1])
    return sum(x*f(i) for i,x in enumerate(h))

def ryser(m,k,a,b):
    # Count subsets of the repeated columns by their occupancy histogram.
    total=0
    for r in combinations_with_replacement(range(k+1),m):
        s = sum(r)
        ways = f(m)//prod(f(c) for c in Counter(r).values())
        total += (-1)**(m*k-s)*ways*prod(comb(k,i)*(a*i+b*s)**k for i in r)
    return Q(total, f(k)**m)

def positive(h):
    # Rational Schur complements.
    a = h
    while a:
        p = a[0][0]
        assert p > 0
        a = [[a[i][j]-a[i][0]*a[0][j]/p for j in range(1,len(a))]
             for i in range(1,len(a))]

def permanents():
    cases=0
    for m in range(4,9):
        for a,b in [(1,0),(1,3),(5,1),(2*m,-1),(m,-1)]:
            v = [laguerre_power(m,k,a,b) for k in range(12)]
            for k in range(7):
                assert v[k]==ryser(m,k,a,b)
                cases+=1
            assert v[0]==1
            if b==0:
                assert all(z==1 for z in v)
            else:
                for d in (0,1):
                    positive([[v[i+j+d] for j in range(6)] for i in range(6)])
    print(cases,'exact permanent comparisons, including replication zero')
    print('Unshifted and shifted order-six Hankel tests passed for all nonconstant samples')

def squares(N=16):
    # Generate W(q,t) from (t W')' = (q+t) W, W(q,0) = 1.
    P = [[Q(1)]]
    for n in range(1,N+1):
        r = [0]+P[n-1]
        if n>=2:
            for j,x in enumerate(P[n-2]):
                r[j]+=x
        P.append([Q(x,n*n) for x in r])
    M = {}
    for n in range(N+1):
        c=[0]*(n+1)
        for j in range(n+1):
            for i,x in enumerate(mul(P[j],P[n-j])):
                c[i]+=x
        for i,x in enumerate(c):
            M[n-i,i]=x*f(n-i)*f(i)**2
            if (n-i)%2:
                assert x==0
        assert M[0,n]==comb(2*n,n)
        for d in (-1,1):
            for k in range(13):
                q = (2*k+1)*d
                v = sum(x*q**i for i,x in enumerate(c))
                assert v == Q((2*d)**n * sum(comb(n,j)**2*comb(k+j,n) for j in range(n+1)),f(n))
    basis = [(b,n-b) for n in range(N//2) for b in range(n+1)]
    for A,B,C in [(1,0,0),(2,1,0),(2,-1,0),(0,0,1),(4,0,-1)]:
        def entry(b,i):
            return A*M[b,i]+B*M[b+1,i]+C*M[b,i+1]
        positive([[entry(b+c,i+j) for b,i in basis] for c,j in basis])
    print((N+1)*2*13,'square coefficient comparisons through degree',N)
    print('Five joint moment and support matrices of order',len(basis),'passed')
if __name__=='__main__':
    permanents()
    squares()
