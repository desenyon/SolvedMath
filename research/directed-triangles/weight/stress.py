"""Small finite diagnostics, independent of Lean. Uses Python's integers only."""
from itertools import combinations, product
from collections import Counter

stats = Counter()


def subs(S):
    for k in range(1, len(S) + 1):
        for D in combinations(sorted(S), k):
            yield set(D)


def triangle(O):
    return any(x in O[z] for x in range(len(O)) for y in O[x] for z in O[y])


def cuts(O, T):
    for z in range(len(O)):
        for D in subs({u for u in T if z in O[u]}):
            A = {v for v in T - D if O[v] & D}
            yield D, A


def mass(q, S):
    return sum(q[x] for x in S)


def validate(O, T, tests, q):
    return all(mass(q, D) <= mass(q, A) for D, A in tests)


def check(O, T, tests, q):
    stats['positive feasible assignments'] += 1
    Q = mass(q, T)
    for x in T:
        R = O[x] & T
        assert R and 3 * q[x] + mass(q, R) <= Q
        for D, A in tests:
            if x in A:
                assert mass(q, D) + q[x] <= mass(q, A) + 2 * mass(q, R)
                stats['reserve inequalities'] += 1
    assert sum(q[x]*(len(seconds(O, x))-len(O[x])) for x in T) >= 0
    p = list(q)
    while True:
        large = [x for x in T if p[x] > 2 * mass(p, O[x] & T)]
        if not large:
            break
        p[min(large)] -= 1
        assert validate(O, T, tests, p)
        stats['unit reductions'] += 1
    assert 7*max(p[x] for x in T) <= 2*mass(p, T)


def seconds(O, x):
    return set().union(*(O[y] for y in O[x])) - O[x] - {x}


def spread(O):
    n = len(O)
    U = set(range(n))
    d = min(map(len, O))
    assert d > 0 and not triangle(O)
    assert all(x not in O[x] and all(x not in O[y] for y in O[x]) for x in U)
    a = [len(seconds(O, x))-len(O[x]) for x in U]
    inc = [sum(z in s for s in O) for z in U]
    for c in range(1, n+2):
        assert 7*c <= 2*sum(max(0, c+x) for x in a)
        stats['second neighborhood inequalities'] += 1
    for k in range(1, d+1):
        for b in range(max(0, n-2*k), n+1):
            assert 7*(2*k+b+1-n) <= 2*sum(max(0, b-x) for x in inc)
            stats['shortage inequalities'] += 1


def small():
    for n in range(1, 6):
        U = set(range(n))
        E = list(combinations(range(n), 2))
        for word in product(range(3), repeat=len(E)):
            O = [set() for _ in U]
            for a, (i, j) in zip(word, E):
                if a == 1:
                    O[i].add(j)
                if a == 2:
                    O[j].add(i)
            stats['orientations'] += 1
            if not all(O) or triangle(O):
                continue
            spread(O)
            stats['triangle-free orientations with no sink'] += 1
            positive = False
            for T in subs(U):
                if not all(O[x] & T for x in T):
                    continue
                tests = tuple(cuts(O, T))
                if any(not A for _, A in tests):
                    continue
                for w in product(range(1, 4), repeat=len(T)):
                    q = dict(zip(sorted(T), w))
                    if validate(O, T, tests, q):
                        check(O, T, tests, [q.get(i, 0) for i in range(n)])
                        positive = True
            assert positive


def examples():
    for d in range(1, 22):
        for n in (3*d+1, 3*d+2, 4*d):
            O = [{(i+j) % n for j in range(1, d+1)} for i in range(n)]
            spread(O)
    O = [{1}, {2}, {3}, {0, 4}, {5}, {0, 1, 2}]
    q = [3, 1, 2, 2, 2, 1]
    V = set(range(6))
    for i in range(2):
        spread(O)
        tests = list(cuts(O, V))
        assert validate(O, V, tests, q)
        check(O, V, tests, q)
        assert 4*q[0] > sum(q)
        if i == 0:
            assert q[0] > 2*mass(q, O[0])
        else:
            assert all(q[x] <= 2*mass(q, O[x]) for x in V)
            assert 7*q[0] == 2*sum(q)
            assert ({1, 2, 3}, {0}) in tests
        better = next(w for w in product(range(1, 5), repeat=len(V))
                      if validate(O, V, tests, w) and 4*max(w) <= sum(w))
        check(O, V, tests, better)
        print('six vertices', O, 'weights', q, 'alternative', better)
        O = [{1}, {2, 4}, {3, 4}, {0, 4}, {5}, {0}]
        q = [4, 2, 1, 1, 3, 3]


if __name__ == '__main__':
    small()
    examples()
    for k, v in sorted(stats.items()):
        print(k, v)
