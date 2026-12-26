"""Independent integer computation via inclusion-exclusion. No proof inputs."""
from fractions import Fraction
from itertools import permutations
from math import factorial
import numpy as np

def bh(X):
    half = len(X)//2
    J = np.kron([[0,-1],[1,0]],np.eye(half,dtype=int))
    return X.trace()*np.eye(2*half,dtype=int)-X-J@X.T@J.T

def raw(X):
    # Python indices start at zero.
    Y = np.zeros((6,6),dtype=int)
    loc = [0,1,2,4,5]
    Y[:5,:5] = bh(X)[np.ix_(loc,loc)]
    Y[1:5,1:5] += bh(X[np.ix_([1,2,4,5],[1,2,4,5])])
    K = np.zeros_like(Y)
    L = np.zeros_like(Y)
    K[5,0], K[1,2], K[2,1], K[3,5], K[4,4] = 2,1,-1,-1,1
    L[5,3], L[1,5], L[2,4], L[3,2], L[4,1] = 2,1,-1,1,-1
    return Y + K@X@K.T + L@X.T@L.T

def determinant(M):
    # Fraction-free elimination in unbounded Python integers
    A = M.tolist()
    n = len(A)
    sign = prev = 1
    for i in range(n-1):
        if not A[i][i]:
            r = next((j for j in range(i+1,n) if A[j][i]),None)
            if r is None:
                return 0
            A[i],A[r] = A[r],A[i]
            sign *= -1
        pivot = A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                val = A[j][k]*pivot-A[i][k]*A[j][i]
                A[j][k],rem = divmod(val,prev)
                assert not rem
        prev = pivot
    return sign*A[-1][-1]

I = np.eye(6,dtype=int)
T = np.array([[raw(np.outer(a,b)) for b in I] for a in I])
assert np.max(abs(T)) <= 4
assert (raw(I) == np.diag([4,8,8,8,8,8])).all()
assert (np.einsum('abii,i->ab',T,[2,1,1,1,1,1]) == 8*I).all()
print('Both weighted marginal identities hold.')
z = [0]*6
for p in permutations(range(6)):
    flips = sum(p[i]>p[j] for j in range(6) for i in range(j))
    terms = T[range(6),p]
    for mask in range(64):
        S = [i for i in range(6) if mask>>i & 1]
        M = terms[S].sum(axis=0)
        z[p[0]] += (-1)**(flips+6-len(S))*determinant(M)
print('Signed totals grouped by first image, zero-based order', z)
print('Raw contraction', sum(z))
assert sum(z) == -1024
g = Fraction(2*sum(z),8**6)
print('Normalized map contraction',g)
for n in [6,7]:
    print('Dimension',n,'Phi',g*factorial(n-6)/factorial(n))
