"""Independent exact test of the two sharpness families. Python 3 standard library."""
from math import factorial

# Integer combinations of powers of a primitive q-th root of unity.
# Perform cyclic convolution first, reducing by Phi_q only for comparison.
phi = {2:[1,1],3:[1,1,1],4:[1,0,1],5:[1]*5,6:[1,-1,1]}

def reduce_root(vec):
    a, poly = list(vec), phi[len(vec)]
    while len(a) >= len(poly):
        b = a[-1]
        for k,w in enumerate(reversed(poly)):
            a[-k-1] -= w*b
        assert a.pop() == 0
    assert not any(a[1:]), a
    return a[0]

def permanent(matrix, q):
    # Subset dynamic programming, rows in their original order.
    f = {0:[1]+[0]*(q-1)}
    for row in matrix:
        g = {}
        for mask, coeff in f.items():
            for j, terms in enumerate(row):
                if mask >> j & 1:
                    continue
                dest = g.setdefault(mask | (1 << j), [0]*q)
                for power,weight in terms:
                    for k,value in enumerate(coeff):
                        dest[(k+power)%q] += weight*value
        f = g
    return reduce_root(f[(1 << len(matrix))-1])

def gap(p, q, a, b, c, real):
    assert a*a+b*b == c*c
    order = 2 if real else q
    vectors = [((0,c),(0,0))]*p
    for j in range(q):
        if real and j >= 2:
            vectors.append(((0,0),(0,c)))
        else:
            vectors.append(((j,a),(0,b)))
    def inner(v,w):
        return [(l-k,x*y) for (k,x),(l,y) in zip(v,w) if x*y]
    h = [[inner(v,w) for w in vectors] for v in vectors]
    for j in range(len(h)):
        assert h[j][j] and sum(x for k,x in h[j][j] if k == 0) == c*c
    left,right = [row[:p] for row in h[:p]],[row[p:] for row in h[p:]]
    return permanent(h,order) - permanent(left,order)*permanent(right,order)

def check():
    count = 0
    for p in range(2,7):
        for q in range(2,7):
            ratios = set()
            for a,b,c in [(3,4,5),(5,12,13),(7,24,25),(9,40,41)]:
                # All Gram entries scaled by c^2. Compare against AIRR (8).
                value = gap(p,q,a,b,c,False)
                assert value == (factorial(p+q)-factorial(p)*factorial(q))*a**(2*q)*c**(2*p)
                value = gap(p,q,a,b,c,True)
                scale = a**4*c**(2*(p+q)-4)
                assert value > 0 and value % scale == 0
                ratios.add(value//scale)
                count += 2
            assert len(ratios) == 1
    print('Exact permanent differences checked on',count,'matrices.')
    print('Both block sizes range from 2 through 6. Four rational parameters per family.')
    print('All complex comparisons with the published formula and real scaling checks passed.')

if __name__ == '__main__':
    check()
