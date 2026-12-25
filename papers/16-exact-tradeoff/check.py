"""Separate small examples. No certificates or generated lemmas feed the Lean proof."""
from itertools import combinations, combinations_with_replacement
from math import factorial, prod


def falling(x, k):
    return prod(x-i for i in range(k))


def check(b, d, D):
    rows = list(combinations(range(b), d))
    L, m = len(rows), 3*D
    a = [(-2)**i for i in range(L+1)] + [0]
    for i, data in enumerate(rows + [(), ()]):
        flag = i != L
        value = a[L]*(1-flag) + sum(a[j] for j, row in enumerate(rows)
                                    if set(row) <= set(data))
        assert value == a[i]

    # Barycentric coordinates of the signed extrapolation in the triple grid.
    targets = [m*(-2)**(L-1-i) for i in range(L)]
    targets.append(D-sum(targets))
    grid = []
    for word in combinations_with_replacement(range(L+1), D):
        counts = [0]*(L+2)
        for i in word:
            if i == L:
                counts[-1] += 3
            else:
                counts[i] += 2
                counts[i+1] += 1
        assert sum(x*y for x, y in zip(counts, a)) == 0
        w = prod(falling(t, word.count(i))//factorial(word.count(i))
                 for i, t in enumerate(targets))
        grid.append((counts, w))

    signed = [0]*(L+2)
    signed[0], signed[L], signed[-1] = -m*a[L], m, m*a[L]
    tested = 0
    for r in range(D+1):
        for event in combinations_with_replacement(range(L+2), r):
            pattern = [(i, event.count(i)) for i in set(event)]
            def total(z):
                return factorial(m-r)*prod(falling(z[i], k) for i, k in pattern)
            actual = sum(w*total(c) for c, w in grid)
            assert actual == total(signed)
            endpoint = factorial(m) if all(i == L for i in event) else 0
            assert (actual-endpoint) % 2**L == 0
            tested += 1
    print(f'b={b} d={d} D={D} L={L}  grid={len(grid)}  patterns={tested}  OK')


if __name__ == '__main__':
    for args in [(6, 1, 1), (9, 1, 2), (6, 2, 2), (5, 2, 3), (5, 3, 3)]:
        check(*args)
