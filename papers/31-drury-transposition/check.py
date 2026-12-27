"""Independent finite comparisons. No output is used as a proof input."""
from collections import defaultdict
from itertools import permutations, product
from math import factorial, prod, log, isclose
from random import Random


def direct(rows):
    n = len(rows)
    A = [[sum(x.conjugate()*y for x, y in zip(a, b)) for b in rows] for a in rows]
    full = selected = 0
    for p in permutations(range(n)):
        term = prod(A[i][p[i]] for i in range(n))
        full += term
        if p[0] and p[p[0]] == 0:
            selected += term
    return full, selected


def expand(rows):
    data = {(0, 0, 0): 1}
    for row in rows:
        new = defaultdict(complex)
        for k, a in data.items():
            for j, b in enumerate(row):
                v = list(k)
                v[j] += 1
                new[tuple(v)] += a*b
        data = new
    return data


def square(a):
    return (a*a.conjugate()).real


def norm(rows, marked=False):
    return sum(square(a)*factorial(u)*factorial(v)*factorial(w + int(marked))
               for (u, v, w), a in expand(rows).items())


def compare(other):
    full, selected = direct([(0, 0, 1)] + other)
    assert full == norm(other, True)
    assert selected == sum(square(x[2])*norm(other[:i]+other[i+1:])
                           for i, x in enumerate(other))
    assert 0 < full.real < 2**53 and 0 <= selected.real < 2**53


if __name__ == '__main__':
    rng = Random(25091)
    for complex_rows in (False, True):
        for m in range(1, 7):
            for trial in range(16):
                rows = [tuple(complex(rng.randint(-1, 1),
                                      rng.randint(-1, 1) if complex_rows else 0)
                              for _ in range(3)) for _ in range(m)]
                rows = [r if any(r) else (1, 0, 0) for r in rows]
                if trial == 0:
                    rows = [(0, 0, 1)]*m
                if trial == 1:
                    rows = [(1, 1, 0)]*m
                compare(rows)
    print('192 permutation and coefficient comparisons passed at orders 2 through 7')
    # Exact binary64 arithmetic here uses only Gaussian integers of small magnitude.
    rings = [(z.conjugate(), z, 2) for z in [1,1j,-1,-1j]]
    compare(rings + [(-1j,1j,0), (1,1,0)])
    print('Real Gram matrix with conjugate coordinate pairs passed')
    tests = 0
    for start in range(2, 7):
        sizes = range(start, start+4)
        options = [[(v,w) for v in range(s+1) for w in range(s-v+1)
                    if v+w == 0 or 2*v+w >= s] for s in sizes]
        for states in product(*options):
            # Use a first-active factor of (4/3)^ceil(start/2) to compare by integers.
            V = W = 0
            cap = start
            rhs = 1
            for s, (v,w) in zip(sizes, states):
                cap += s
                rhs *= cap**(v+w)
                V += v
                W += w
            q = (start+1)//2 if V+W else 0
            assert factorial(V)*factorial(W+1)*4**q <= rhs*3**q
            tests += 1
    print(tests, 'exact ring comparisons passed')
    for t in range(1, 80):
        for j in range(1, 1000):
            d = j/10
            def cap(x):
                return (1+log(max(1,x/d)))/max(x,d)
            rhs = cap(t+1)+(1/t-1/(t+1))*log(max(1,(t+1)/d))
            assert cap(t) <= rhs or isclose(cap(t), rhs, rel_tol=1e-13)
    print(79*999, 'floating-point comparisons of the discrete logarithmic estimate passed')
