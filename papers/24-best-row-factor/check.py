"""Small independent experiments. None of these values is used by Lean."""
import itertools as it
from math import log, exp, factorial, prod
from functools import lru_cache
import numpy as np

rng = np.random.default_rng(261240351)

@lru_cache(None)
def orders(n):
    return np.array(list(it.permutations(range(n))))

def tails(p):
    ranks = orders(len(p))
    return (ranks[:, None, :] >= ranks[:, :, None]) @ p

def balance(a):
    a = np.array(a, dtype=float)
    x = np.log(a)
    for _ in range(300):
        y = np.log(a) + np.log(tails(np.exp(x))).mean(axis=0)
        if np.ptp(y-x) < 2e-13:
            break
        x = y-y.max()
    assert np.ptp(y-x) < 2e-13
    c = (y-x).mean()
    p = np.exp(x)/np.exp(x).sum()
    for q in [p, *np.eye(len(p)), *rng.dirichlet(np.ones(len(p)), 20)]:
        mask = q > 0
        r = (tails(q)/tails(p)) @ p
        assert abs(r.mean()-1) < 1e-11
        z = q[mask] @ (np.log(a[mask]/q[mask])+np.log(tails(q)[:, mask]).mean(axis=0))
        assert z <= c+1e-11
        if q is p:
            assert abs(z-c) < 1e-11
    return p, exp(c)

def permanent(A):
    return np.prod(A[np.arange(len(A)), orders(len(A))], axis=1).sum()

def split(a,b):
    return a/(a+b)

def cost(u,v):
    return v/u-1-log(v/u)

def test_profile(a):
    k = len(a)
    p, R = balance(a)
    ref = [split(u,v) for u,v in it.product(p,repeat=2)]
    actual = [1.]
    for t,s,u,v in it.product(range(k),repeat=4):
        z = split(a[t]*a[u], a[s]*a[v])
        actual.append(z)
        if a[t] != a[s]:
            assert max(abs(z-split(p[t],p[s])), abs(z-split(p[u],p[v]))) > 1e-9
    # Roundoff threshold for the diagnostic only
    gap = min(cost(u,v) for u,v in it.product(actual,ref) if abs(u-v)>1e-10)
    eps = gap/(k*(2*k+2)**2)
    assert eps > 0
    ratios = []
    for n in range(k,7):
        for m in range(1,n+1):
            for _ in range(12):
                A = rng.integers(0,5,(n,n)).astype(float)
                A[np.arange(n),np.arange(n)] += 1
                for i in range(m):
                    A[i] = rng.permutation([*a,*([0]*(n-k))])
                upper = (R*exp(-eps))**m * prod(A[m:].sum(axis=1))
                ratios.append(permanent(A)/upper)
    assert max(ratios) < 1
    print(a, 'R %.10f  diagnostic saving %.4g  matrices %d  max ratio %.7f' %
          (R,eps,len(ratios),max(ratios)))

for n in range(1,7):
    _,R = balance([3]*n)
    assert abs(R**n - factorial(n)*3**n) < 1e-7
for a,b in [(2,1),(9,4),(1,1)]:
    _,R = balance([a,b])
    assert abs(R**2 - permanent(np.array([[a,b],[b,a]]))) < 1e-10
print('Uniform rows through size 6 and three two-entry rows passed.')
for row in [(1,1,2),(1,2,3),(1,1,4,4),(1,2,3,4,5),(1,2,2,3,3,4)]:
    test_profile(row)
