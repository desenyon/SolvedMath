"""Cross-check the constructions and the obstruction test without a SAT solver."""
from itertools import combinations, product


def check_labels(q, color, m):
    v = range(q)
    assert all(color(i, j) == color(j, i) for i in v for j in v)
    for i, j, c in product(v, v, range(3)):
        if i == j or color(i, j) != c:
            common = [k for k in v if k != i and k != j and color(i, k) == color(j, k) == c]
            assert len(common) >= m
    print(f'{q} labels, all equal and unequal pairs passed with multiplicity {m}')


def band(i, j):
    d = min((i-j) % 13, (j-i) % 13)
    return (2, 0, 1, 1, 2, 0, 2)[d]


def cube(i, j):
    d = i ^ j
    if d in (1, 2, 4, 8, 15):
        return 0
    if d in (3, 5, 7, 10, 11):
        return 1
    return 2


def compare(a):
    # Enumerate the two rows at fixed centers with the central edge
    # avoiding color c. A set bit denotes an edge of color c.
    leaves = range(2*a)
    full = set(leaves)
    choices = [set(s) for s in combinations(leaves, a)]
    rows = [set(i for i in leaves if (mask >> i) & 1) for mask in range(1 << (2*a))]
    for red in rows:
        splits = [full - s for s in choices if red.isdisjoint(s)]
        for blue in rows:
            blocked = len(red) > a or len(blue) > a or bool(red & blue)
            fits = any(blue.isdisjoint(s) for s in splits)
            assert fits != blocked
    print(f'a={a}: {len(rows)**2} row pairs agree with direct leaf selection')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    check_labels(13, band, 1)
    check_labels(16, cube, 2)
    for size in range(1, 6):
        compare(size)
