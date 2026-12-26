"""Independent numerical tests of the normalization and inequalities. Requires NumPy."""
from itertools import permutations
from math import exp, factorial, prod
import numpy as np

rng = np.random.default_rng(5304)

def mixed(A):
    # Inclusion-exclusion extracts the square-free coefficient.
    n = len(A)
    z = sum((-1)**(n-mask.bit_count()) *
            np.linalg.det(A[[i for i in range(n) if mask >> i & 1]].sum(axis=0))
            for mask in range(1, 2**n))
    assert abs(z.imag) < 1e-9 and z.real > -1e-9
    return max(z.real,0.)

def direct(A):
    n = len(A)
    signs = {p: (-1)**sum(p[i] > p[j] for i in range(n) for j in range(i+1,n))
             for p in permutations(range(n))}
    return sum(signs[p]*signs[q]*prod(A[i,p[i],q[i]] for i in range(n))
               for p in signs for q in signs)

def gaussian(n):
    return rng.normal(size=(n,n)) + 1j*rng.normal(size=(n,n))

def balanced(n):
    # Each basis sums to I. A mixture makes different slots noncommuting.
    T = np.zeros((n,n,n),complex)
    for _ in range(n+1):
        U = np.linalg.qr(gaussian(n))[0]
        T += np.array([np.outer(u,u.conj()) for u in U])
    return T/(n+1)

for n in range(2,7):
    assert abs(mixed(np.array([np.eye(n)/n]*n))-factorial(n)/n**n) < 1e-9
    Z = np.diag([1.]+[0.]*(n-1))
    assert mixed(np.array([Z]*n)) == 0.
    for trial in range(15):
        T = balanced(n)
        assert np.allclose(T.sum(axis=0),np.eye(n))
        if n>2:
            assert np.linalg.norm(T[0]@T[1]-T[1]@T[0]) > 1e-9
        a = np.linalg.eigvalsh(T)
        d = mixed(T)
        if trial==0 and n<=5:
            assert abs(d-direct(T))<1e-9
        assert np.prod((1-a)**(1-a)) <= d+1e-9
        assert d <= exp((np.sum(a*a)-n)/16)+1e-9
        # Every label appears n times across n endpoint words.
        V = rng.permutation(np.repeat(np.arange(n),n)).reshape(n,n)
        assert np.all(np.bincount(V.ravel())==n)
        def gap(B):
            return np.mean([np.log(mixed(B[v])) for v in V])-np.log(mixed(B))
        M = np.eye(n)+gaussian(n)/(2*n)
        S = M.conj().T@T@M
        S /= np.trace(S,axis1=1,axis2=2)[:,None,None]
        for v in V:
            assert mixed(S[v]) <= exp((np.linalg.norm(S[v])**2-n)/16)+1e-9
        g = gap(T)
        assert g <= 15*n/16
        assert abs(g-gap(S))<1e-6
    print('Dimension', n, 'passed 15 trials and uniform and singular controls')
