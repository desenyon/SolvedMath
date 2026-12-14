"""Exact checks of the local computations and all five witnesses, Python 3.9+."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod

if not __debug__:
    raise RuntimeError("Run without optimization so that assertions are enabled.")

SIGNS = [-1, 1]


def mean(items):
    xs = list(items)
    return sum(xs, F(0)) / len(xs)


def factor(xs):
    return 1 + F(1, 9) * sum(a*b for a, b in combinations(xs, 2))


def local_arithmetic():
    for x, y, z in product(SIGNS, repeat=3):
        v = F(3, 4) * (1 - F(x*y + x*z + y*z, 3))
        assert v == int(len({x, y, z}) == 2)
    for x, y, i, j in product(SIGNS, repeat=4):
        t = F(x*y, 3)
        ordinary = (1-t)*(1-i*j*t)
        cross = (1-i*t)*(1-j*t)
        if i != j:
            assert ordinary == cross == F(8, 9)
        else:
            assert ordinary == (1-t)**2
            assert cross == (1-i*t)**2 == F(10, 9)*(1-F(3, 5)*i*x*y)
    moments = []
    for d in range(4):
        values = []
        for xs in product(SIGNS, repeat=d):
            f = factor(xs)
            assert f == mean(prod(1 - F(x*y, 3) for x in xs) for y in SIGNS)
            assert F(8, 9) <= f <= F(4, 3)
            values.append(f**3)
        moments.append(mean(values))
    A = F(272, 243)
    assert moments == [1, 1, F(28, 27), A]
    assert moments[2] / A == F(63, 68)
    assert F(3**6, 2**3)*A == 102

    # All orientations of all three local factors.
    vectors = [(F(1), F(1)), (F(3, 2), F(1)), (F(1), F(3, 2))]
    maxima = [F(0)] * 4
    for v in product(vectors, repeat=3):
        k = sum(a != b for a, b in v)
        ratio3 = mean(prod(column) for column in zip(*v))**3
        ratio3 /= prod(mean(t**3 for t in row) for row in v)
        maxima[k] = max(maxima[k], ratio3)
    assert maxima == [1, F(25, 28), F(2197, 2450), 1]
    alpha = F(193, 200)
    beta = F(993, 1000)
    decay = F(997, 1000)
    assert max(maxima[1:3]) < alpha**3
    assert F(3, 2)**3 < 4
    assert 1 - (1-alpha)*F(1, 5) == beta
    assert beta**3 <= decay**7
    assert F(63, 68) <= decay**4
    assert F(64, 102) <= decay**84
    assert decay < F(2499, 2500)**6
    assert decay**50 <= F(861, 1000)
    assert decay**500 <= F(861, 1000)**10 < F(23, 100)
    print("Local identities, exact moment and loss estimates passed.")


def residue_check():
    for r in range(6):
        a, b = r % 2, r // 2
        n, count = 7*a + 8*b, 194**a * 450**b
        assert n % 6 == r and n <= 23
        assert 100*count**6 > 23*102**n
        print("Residue", r, "order", n, "count", count, "sixth-power margin positive")


def matrix_count():
    count = disagree = 0
    for bits in product(SIGNS, repeat=9):
        rows = [bits[i:i+3] for i in range(0, 9, 3)]
        if all(abs(sum(line)) == 1 for line in rows + list(zip(*rows))):
            count += 1
            disagree += (sum(rows[0]) != sum(rows[1]))
    assert (count, disagree) == (102, 60)
    print("K3,3 matrices:", count, "with minority disagreements:", disagree)


# The first two graphs supply the recurrence. The others are extra checks.
# Right neighbors have labels 1 through k.
WITNESSES = [
    ("23 123 123", 1, (5, 2, 0, 0), 194),
    ("123 124 134 234", None, (6, 16, 9, 0), 450),
    ("34 123 124 124", 3, (5, 6, 4, 0), 878),
    ("123 123 145 245 345", None, (6, 12, 33, 12), 2022),
    ("45 123 123 125 345", 4, (6, 6, 13, 6), 4002),
]


def check_witness(r, encoded, extra, expected, target):
    rows = encoded.split()
    k = len(rows)
    edges = [(i, k + int(j) - 1) for i, row in enumerate(rows) for j in row]
    if extra is not None:
        edges.extend([(0, 2*k), (k+extra-1, 2*k)])
    assert len(edges) == 3*r//2 == len(set(edges))
    incident = [[i for i, e in enumerate(edges) if v in e] for v in range(r)]
    assert [len(xs) for xs in incident] == [3]*(2*k)+[2]*(r % 2)
    # Direct binary assignments, with no Fourier identity used.
    masks = [sum(1 << i for i in xs) for xs in incident if len(xs) == 3]
    count = sum(all((state & m) not in (0, m) for m in masks)
                for state in range(1 << len(edges)))
    assert count == target and (50*count)**6 > 41**6*102**r

    # Independently generate the even subgraphs row by row.
    choices = [[()] + list(combinations(row, 2)) for row in rows]
    c = Counter()
    for pairs in product(*choices):
        freq = Counter(digit for pair in pairs for digit in pair)
        if all(v % 2 == 0 for v in freq.values()):
            c[sum(freq.values())] += 1
    assert c[0] == 1 and set(c) <= {0, 4, 6, 8, 10}
    assert tuple(c[i] for i in (4, 6, 8, 10)) == expected
    z = sum(n*F(-1, 3)**i for i, n in c.items())
    assert 2**len(edges) * F(3, 4)**(2*k) * z == target
    print("Order", r, "even sets", sorted(c.items()), "valid colorings", count)


if __name__ == "__main__":
    local_arithmetic()
    matrix_count()
    residue_check()
    for r, row in enumerate(WITNESSES, start=7):
        check_witness(r, *row)
