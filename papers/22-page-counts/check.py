"""Standalone cross-checks. The Lean library imports no data from these computations."""
from itertools import combinations, permutations, product
from math import exp, log, sqrt, ceil, log1p, comb
from collections import Counter

# Legal guesses in one four-page block specify a subset of at most four
# legal colors. An illegal guess has no effect. Exhaust all ordered pairs
# of those subsets on a nine-color palette.
def check_blocks():
    pairs = list(permutations(range(9), 2))
    masks = []
    for length in range(5):
        for S in combinations(range(9), length):
            masks.append(tuple(sum(1 << j for j, pair in enumerate(pairs)
                                   if pair[i] not in S) for i in range(2)))
    counts = Counter((u[0] & v[1]).bit_count() for u, v in product(masks, repeat=2))
    assert sum(counts.values()) == sum(comb(9,j) for j in range(5))**2
    assert min(counts)==20 and counts[20]==126
    print('Two blocks of four, nine legal colors')
    print('Ordered guess-set pairs', sum(counts.values()))
    print('Least number of ordered misses', min(counts), 'attained by', counts[20])
    print('Spine capacity per ordered color pair', 2*9)

# Check all subsets of small Hamming spaces, including those that are
# not Hall obstructions. Score every neighborhood by direct comparison.
def check_lines(k,q):
    A = list(product(range(q), repeat=k))
    count = 0
    for mask in range(1<<len(A)):
        T = [a for j,a in enumerate(A) if mask>>j & 1]
        mass = sum(len({x[:i]+x[i+1:] for x in T}) for i in range(k))
        degree = 2*sum(sum(i!=j for i,j in zip(x,y))==1 for x,y in combinations(T,2))
        assert degree + k*len(T) + mass*k**2 >= 2*k*k*len(T)
        if mass<len(T):
            assert len(T)>k**k
            count+=1
    print('k', k, 'q', q, 'families', 1<<len(A), 'deficient', count)

# Analytic estimates evaluated independently in the log domain.
def check_rounding(k,d):
    t = sqrt(2*log(2*d)/k)
    assert t<=1/12 and k*t*t>=1
    a = log(d/k)
    n = ceil(d*(a+12*t))
    r = ceil(d*t)
    assert 1<r<d
    assert a-5*t <= (1-1/r)*log((d-r)/k)
    assert n/d<=a+13*t
    assert log(n+1)+log(k)+log(d)<=log(t)+k*log(k)
    pm = exp(n*log1p(-1/d))
    assert d*pm <= (1-6*t)*k
    for q in (d,k+d):
        assert (n/(n+1)+k)*log(q) + k*d*pm*t/(1-t) < t*(1-3*t)*k*k
    print('k', k, 'd', d, 'palette subset',r,'sufficient page count',n)

if __name__=='__main__':
    check_blocks()
    for k,q in ((1,6),(2,3),(2,4),(3,2)):
        check_lines(k,q)
    for k,d in ((5000,5000),(5000,10000),(10000,1000000),(100000,10**11)):
        check_rounding(k,d)
