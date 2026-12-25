"""Direct finite checks, independent of the proposed induction."""
from itertools import combinations, product
from collections import Counter
from math import log, exp, lgamma, sqrt
if not __debug__:
    raise RuntimeError("Run this check with assertions enabled")

def check(n):
    edges=list(combinations(range(n),2))
    def degree(m):
        a=[0]*n
        for e,(i,j) in enumerate(edges):
            if m>>e&1:
                a[i]+=1
                a[j]+=1
        return tuple(a)
    degrees=list(map(degree,range(1<<len(edges))))
    def g(d):
        return d+3+3*log(1+d)
    tested=0
    for m,d in enumerate(degrees):
        nb=[[] for _ in d]
        for e,(i,j) in enumerate(edges):
            if m>>e&1:
                nb[i].append(j)
                nb[j].append(i)
        parts=Counter()
        a=m
        while True:
            parts[degrees[a]]+=1
            if not a:break
            a=(a-1)&m
        for b,count in parts.items():
            D=[sum(b[j] for j in row) for row in nb]
            cost=sum(t*(log(g(y))-1)/2-lgamma(t+1) for t,y in zip(b,D))
            assert log(count) <= cost+1e-10
            p=[1/g(max(0,y-1)) for y in D]
            T=[sum(b[j]*p[j] for j in row) for row in nb]
            A=[sqrt(z*exp(1-u)) for z,u in zip(p,T)]
            assert sum(b[i]*A[i]*sum(b[j]*A[j] for j in row) for i,row in enumerate(nb))<=sum(b)+1e-10
            tested+=1
            for k in range(max(1,max(b)),4):
                r=max(1,(max(d)+k-1)//k)
                K=k*k*r
                s=[k*r-t for t in d]
                delta=[k-t for t in b]
                target=n*(k/2*(log(K)-1+(3+3*log(K+1))/K)-lgamma(k+1))-sum(s)/(2*r)-log(r)*sum(delta)/2
                target+=sum(x*y/(k*r) for x,y in zip(s,delta))
                target+=sum(delta[i]*sum(delta[j] for j in row) for i,row in enumerate(nb))/(2*K)
                assert cost<=target+1e-10,(m,k,r,cost,target)
    print(n,len(degrees),tested)
for n in range(1,6):check(n)
