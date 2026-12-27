"""Small independent integer checks. Neither the proof nor its certificates use this code."""
from math import isqrt, prod
from itertools import permutations
from random import Random

Z = (0, 0)
ONE = (1, 0)
def plus(x, y):
    return x[0]+y[0], x[1]+y[1]
def times(x, y):
    a, b = x
    c, d = y
    return a*c-b*d, a*d+b*c
def conj(x):
    return x[0], -x[1]
def inner(v, w):
    z = Z
    for a, b in zip(v, w, strict=True):
        z = plus(z, times(conj(a), b))
    return z

def permanent(A):
    """Subset expansion, rows first. The keys are masks for the used columns."""
    layer = {0: ONE}
    for row in A:
        nxt = {}
        for mask, v in layer.items():
            for col, x in enumerate(row):
                bit = 1 << col
                if not (mask & bit) and x != Z:
                    nxt[mask|bit] = plus(nxt.get(mask|bit, Z), times(v, x))
        layer = nxt
    return layer.get((1 << len(A))-1, Z)

def test(vectors):
    A = [[inner(v, w) for w in vectors] for v in vectors]
    m = len(A)//2
    assert all(A[2*i][2*i+1] == Z for i in range(m))
    G = [[plus(times(A[i][j], A[i+1][j+1]), times(A[i][j+1], A[i+1][j]))
          for j in range(0, 2*m, 2)] for i in range(0, 2*m, 2)]
    pa, ia = permanent(A)
    pg, ig = permanent(G)
    assert ia == ig == 0 and pg >= 0
    # Enclose each permutation term separately, keeping exact roots exact.
    b = 10**36
    lo = hi = 0
    for perm in permutations(range(m)):
        n = b*b*prod(x*x+y*y for x,y in (G[i][j] for i,j in enumerate(perm)))
        t = isqrt(n)
        lo += t
        hi += t + int(t*t != n)
    assert pg*b <= lo <= hi <= pa*b
    positive = all(A[i][i] != Z for i in range(2*m))
    diag = all(x == Z or i//2 == j//2 for i,row in enumerate(A) for j,x in enumerate(row))
    if positive:
        assert (pa == pg) == diag
        assert (pa*b == hi) == diag
    else:
        assert pa == pg == hi == 0
    return int(any(z[1] for row in G for z in row))

if __name__ == '__main__':
    rng = Random(271828)
    def pair(d):
        a, b = [[(rng.randint(-2,2),rng.randint(-2,2)) for _ in range(d)] for _ in range(2)]
        return [a, [plus(times(inner(a,a),y), times((-1,0),times(inner(a,b),x))) for x,y in zip(a,b)]]
    for m in range(8):
        n = [1, 8, 32, 32, 32, 16, 8, 3][m]
        nonreal = 0
        for j in range(n):
            rows = sum((pair(2 + j%5) for _ in range(m)), [])
            nonreal += test(rows)
        test([[ONE if i == j else Z for j in range(2*m)] for i in range(2*m)])
        if m:
            rows[0] = [Z]*len(rows[0])
            test(rows)
        print(f'm = {m}   random cases = {n}   nonreal block permanents in {nonreal} cases')
    # A shared direction in the second slot and real signs in the first.
    test(sum(([[(a,0),(b,0),Z], [Z,Z,ONE]] for a,b in ((1,0),(0,1),(1,1),(1,-1))), []))
    print('All Gram, zero-column, equality and modulus enclosure checks passed.')
