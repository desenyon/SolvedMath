"""Exact, independent finite tests. Python 3 standard library."""
from fractions import Fraction as Q
from itertools import product
from math import factorial, lcm, prod
from random import Random


def determinant(m):
    a = [list(row) for row in m]
    d = Q(1)
    for k in range(len(a)):
        j = next((j for j in range(k, len(a)) if a[j][k]), None)
        if j is None:
            return Q(0)
        if k != j:
            a[k], a[j] = a[j], a[k]
            d = -d
        d *= a[k][k]
        for r in range(k+1, len(a)):
            ratio = Q(a[r][k], a[k][k])
            for c in range(k+1, len(a)):
                a[r][c] -= ratio*a[k][c]
    return d


def matrix(row, n):
    return [[sum(p*v[i]*v[j] for p, v in row) for j in range(n)] for i in range(n)]


def polar(ms):
    n = len(ms)
    return sum((-1)**(n-sum(bits))*determinant(
        [[sum(m[i][j] for b, m in zip(bits, ms) if b) for j in range(n)] for i in range(n)])
        for bits in product(range(2), repeat=n))


def gram(rows):
    return sum(prod(p for p, _ in s)*determinant([v for _, v in s])**2
               for s in product(*rows))


def test(rows):
    n = len(rows)
    caps = []
    for row in rows:
        assert all(0 <= p <= 1 for p, _ in row)
        for i, (_, v) in enumerate(row):
            for j, (_, w) in enumerate(row):
                assert sum(x*y for x, y in zip(v, w)) == (i == j)
        caps.append(max(1, -(-sum(p for p, _ in row)//1)))
    d = polar([matrix(row, n) for row in rows])
    assert d == gram(rows) and d >= 0
    power = lcm(*caps)
    top = prod(factorial(r)**(power//r) for r in caps)
    assert d**power <= top
    return d, d**power == top


def axis(n, i):
    return tuple(Q(i == j) for j in range(n))


def random_row(n, rng):
    w = [rng.randrange(-3, 4) for _ in range(n)]
    w[0] = 1
    norm = sum(x*x for x in w)
    for i in range(rng.randint(1, n)):
        v = tuple(x-Q(2*w[i]*y, norm) for x, y in zip(axis(n, i), w))
        yield rng.choice([Q(1), Q(1), Q(1, 2), Q(1, 3)]), v


if __name__ == '__main__':
    rng = Random(20261225)
    for n in range(1, 6):
        eye = [(Q(1), axis(n, i)) for i in range(n)]
        assert test([eye]*n) == (factorial(n), True)
        assert test([[x] for x in eye]) == (1, True)
        assert test([[]]+[eye]*(n-1)) == (0, False)
        if n > 1:
            assert test([[eye[0]]]*n) == (0, False)
        count = 12 if n <= 4 else 4
        for _ in range(count):
            test([list(random_row(n, rng)) for _ in range(n)])
        print(f'n={n}   normalization, equality and zero checks passed   {count} random tuples passed')
    rows = [[(Q(1), axis(2, 0))], [(Q(1), (Q(3,5), Q(4,5)))]]
    assert test(rows) == (Q(16, 25), False)
    print('Noncommuting rank-one pair gives 16/25')
