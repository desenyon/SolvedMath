#!/usr/bin/env python3
"""Independent checks for main.tex. Run python3 verify.py (standard library only).

The main witness is expanded to every vertex. The layer bounds are checked
on all labelled graphs through order 6 at an exact rational spectral cap.
Large constructions are checked by a tridiagonal determinant recurrence.
The asymptotic theorems are proved in the paper, not by these finite tests.
"""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
from math import isqrt, prod, sqrt


def check(condition):
    if not condition:
        raise AssertionError("verification failed")


def distances(graph, root):
    dist = [-1] * len(graph)
    dist[root] = 0
    queue = deque([root])
    while queue:
        i = queue.popleft()
        for j in graph[i]:
            if dist[j] == -1:
                queue.append(j)
                dist[j] = dist[i] + 1
    return dist


def witness():
    graph = [[]]
    level = [0]
    for degree in [32, 16, 16, 32]:
        following = []
        for i in level:
            for _ in range(degree):
                j = len(graph)
                graph.append([i])
                graph[i].append(j)
                following.append(j)
        level = following

    n = len(graph)
    root_distances = distances(graph, 0)
    check(min(root_distances) == 0 and max(root_distances) == 4)
    check(max(distances(graph, n - 1)) == 8)
    check(sum(map(len, graph)) == 2 * (n - 1))
    # A positive integer eigenvector certifies the largest eigenvalue.
    x = [[512, 128, 32, 8, 1][i] for i in root_distances]
    check(all(sum(x[j] for j in adj) == 8 * x[i]
              for i, adj in enumerate(graph)))
    # The number of degree-1-to-degree-33 edges supplies an exact test of R.
    pairs = Counter(tuple(sorted((len(adj), len(graph[j]))))
                    for i, adj in enumerate(graph) for j in adj if i < j)
    check(n - 1 > 8 ** 6 and pairs[1, 33] ** 2 > 33 * 8 ** 10)
    randic = sum(count / sqrt(u * v) for (u, v), count in pairs.items())
    print(f"Witness, n={n}, radius=4, rho=8, rank={n-1}, R={randic:.6f}")
    print(f"Edge counts by endpoint degrees: {dict(pairs)}")


def layer_tests():
    by_order, centers, checked_layers = [], 0, 0
    for n in range(2, 7):
        edges = list(combinations(range(n), 2))
        connected = 0
        for mask in range(1 << len(edges)):
            graph = [[] for _ in range(n)]
            for bit, (u, v) in enumerate(edges):
                if mask >> bit & 1:
                    graph[u].append(v)
                    graph[v].append(u)
            if -1 in distances(graph, 0):
                continue
            connected += 1
            # An independent upper bound for the spectral radius. The vector
            # z=(I+A)^8 1 is strictly positive, so Az<=qz implies rho<=q.
            z = [1] * n
            for _ in range(8):
                z = [z[i] + sum(z[j] for j in adj)
                     for i, adj in enumerate(graph)]
            q = max(F(sum(z[j] for j in adj), z[i])
                    for i, adj in enumerate(graph))
            layers = [distances(graph, i) for i in range(n)]
            radius = min(map(max, layers))
            scale = [0] + [q ** (2 * j) / 4 ** (j - 1)
                           for j in range(1, radius + 1)]
            for ds in layers:
                if max(ds) != radius:
                    continue
                centers += 1
                for j in range(1, radius + 1):
                    checked_layers += 1
                    size = ds.count(j)
                    twice = sum(ds[v] == j for u in range(n) if ds[u] == j
                                for v in graph[u])
                    d = F(twice, size)
                    cap = scale[j] * (1 - d / q)
                    check(d < q and size <= cap)
                    if j >= 2:
                        b = ds.count(j - 1) / scale[j - 1]
                        check(size <= 4 * b * (1 - b) * cap)
        by_order.append(connected)
    check(by_order == [1, 4, 38, 728, 26704])
    print(f"{sum(by_order)} connected labelled graphs, "
          f"{centers} centers, {checked_layers} layers checked exactly")


def determinants(q, b, d):
    # Leading minors of qI minus the symmetric quotient on level indicators.
    # At level i the two off-diagonal entries between adjacent levels
    # have product b[i-1]. Only the final diagonal entry includes d.
    prev, cur = 1, q
    check(cur > 0)
    for i, branching in enumerate(b, 1):
        diagonal = q - (d if i == len(b) else 0)
        prev, cur = cur, diagonal * cur - branching * prev
        check(cur >= 0 if i == len(b) else cur > 0)
    return cur


def construction_tests():
    cases = 0
    for r in range(1, 9):
        for q in [F(t, 3) for t in range(12, 91)] + [F(1024), F(10**6)]:
            for d in [0, 2 * (isqrt(int(q)) // 2)]:
                raw = ([q * (q - d)] if r == 1 else
                       [q*q/2] + [q*q/4] * (r-2) + [q*(q-d)/2])
                check(determinants(q, raw, d) == 0)
                check(prod(raw) == q**(2*r) / 4**(r-1) * (1-d/q))
                b = list(map(int, raw))
                check(b[0] >= 2 and b[-1] > d and d % 2 == 0)
                check((determinants(q, b, d) == 0) == (raw == b))
                cases += 1
            if r == 1:
                continue
            raw = ([2*q*q/3, q*q/3] if r == 2 else
                   [q*q/2] + [q*q/4] * (r-3) + [q*q/3] * 2)
            check(determinants(q, raw, 0) == 0)
            check(prod(raw[:-1]) == F(2, 3)*q**(2*r-2) / 4**(r-2))
            b = list(map(int, raw))
            check((determinants(q, b, 0) == 0) == (raw == b))
            cases += 1
    print(f"{cases} branching constructions checked by exact determinants")


if __name__ == "__main__":
    witness()
    layer_tests()
    construction_tests()
