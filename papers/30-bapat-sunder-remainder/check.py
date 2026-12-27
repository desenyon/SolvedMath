"""Optional small-order consistency checks. No input to the formal proof.

The tests use much smaller equators than the asymptotic construction to permit
direct permutation enumeration. They exercise the algebraic identities only.
"""
from collections import defaultdict
from cmath import exp
from itertools import permutations, product
from math import factorial, pi, prod, sqrt


def close(a, b):
    if abs(a-b) > 2e-9 * max(1, abs(a), abs(b)):
        raise ArithmeticError((a, b))


def perm(A):
    return sum(prod(A[i][j] for j, i in enumerate(p)) for p in permutations(range(len(A))))


def matrix_test(A, t):
    n = len(t)
    F = []
    for i, row in enumerate(A):
        sub = A[:i] + A[i+1:]
        F.append([row[j] * perm([r[:j] + r[j+1:] for r in sub]) for j in range(n)])
    p = perm(A)
    for row in F:
        close(sum(row), p)
    q = sum(t[i].conjugate()*t[j]*F[i][j] for i in range(n) for j in range(n))
    return p, q


def check(m, L):
    n = m + L*(L+1)//2
    z = [exp(1j*pi*j/m) for j in range(m)]
    u = [0.] * m
    groups = []
    for s in range(1, L+1):
        r = s*(s+1)//2
        groups.append(range(len(z), len(z)+s))
        z += [exp(2j*pi*j/s) for j in range(s)]
        u += [sqrt((n-r)/r)*(1-(1/sqrt(s)+sqrt(s/L))/4)]*s
    V = [(a.conjugate(), a, h) for a, h in zip(z, u)]
    t = [a.conjugate()*h/n for a, h in zip(z, u)]
    W = sum(h*h/n for h in u)
    A = [[sum(a.conjugate()*b for a,b in zip(v,w)) for w in V] for v in V]
    for row in A:
        for a in row:
            close(a.imag, 0)
    p,q = matrix_test(A,t)
    M = [[a/sqrt(A[i][i].real*A[j][j].real) for j,a in enumerate(row)]
         for i,row in enumerate(A)]
    p2,q2 = matrix_test(M,t)
    close(q/p, q2/p2)
    close(W, n*sum(abs(a)**2 for a in t))
    full, cut, picked, lost = (defaultdict(complex) for _ in range(4))
    for x in product(range(3), repeat=n):
        k = tuple(x.count(d) for d in range(3))
        a = prod(v[d] for v,d in zip(V,x))
        full[k] += a
        if all(d == 0 for d in x[:m]) and all(
            sum((0,2,1)[x[j]] for j in g) % len(g) == 0 for g in groups):
            cut[k] += a
            lost[k] += a*sum(u[j]**2/n for j in range(n) if x[j]!=0)
        picked[k] += sum(t[i]*prod(V[j][2 if j==i else x[j]] for j in range(n))
                         for i in range(n) if x[i]==0)
    def sq(F):
        return sum(prod(map(factorial,k))*abs(a)**2 for k,a in F.items())
    for k in full:
        if k[0] >= m:
            close(full[k], cut[k])
            close(W*full[k], picked[k]+lost[k])
        if max(k[:2]) < m:
            close(full[k], 0)
    close(sq(full),p)
    close(2*sq(cut),p)
    if sq(picked) > n*q.real+1e-9*p.real:
        raise ArithmeticError('extraction')
    print(f'order {n}, equator {m}, rings 1 through {L} passed')


if __name__ == '__main__':
    for case in [(2,1),(3,1),(4,2),(5,2)]:
        check(*case)
