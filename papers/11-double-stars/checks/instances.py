"""Generate the full family of symmetry-reduced instances for one a.
Usage: python3 instances.py 5 path-to-existing-directory
"""

from itertools import combinations, product
from pathlib import Path


class IDPool:
    """Assign consecutive DIMACS variable numbers in order of first use."""

    def __init__(self):
        self.ids = {}
        self.top = 0

    def id(self, key):
        if key not in self.ids:
            self.top += 1
            self.ids[key] = self.top
        return self.ids[key]


import sys

a = int(sys.argv[1])
n = 2 * a + 2
V = range(n)
C = range(3)


def encode(d1, d2, d3):
    p = IDPool()

    def col(i, j, c):
        return p.id((min(i, j), max(i, j), c))

    def heavy(i, c):
        return p.id(("h", i, c))

    clauses = []
    # Exactly one color per edge. For every proposed pair and missing
    # color, demand an obstruction. An auxiliary bit may assert a common
    # neighbor only when both incident edges have the missing color.
    for i, j in combinations(V, 2):
        clauses.append([col(i, j, c) for c in C])
        for c in C:
            clauses.append([-col(i, j, c), -col(i, j, (c + 1) % 3)])
        for c in C:
            L = [col(i, j, c), heavy(i, c), heavy(j, c)]
            for k in V:
                if k in (i, j):
                    continue
                b = p.id(("w", i, j, k, c))
                L.append(b)
                clauses += [[-b, col(i, k, c)], [-b, col(j, k, c)]]
            clauses.append(L)
    # A heavy flag entails degree at least a+1. The complement among
    # the 2a+1 other vertices may contain no (a+1)-set. Also enforce
    # the minimum color degree d1 on every vertex.
    for v, c in product(V, C):
        others = set(V) - {v}
        for A in combinations(others, a + 1):
            clauses.append([-heavy(v, c)] + [col(v, u, c) for u in A])
        for A in combinations(others, n - d1):
            clauses.append([col(v, u, c) for u in A])
    # Sort remaining vertices with the same colour at vertex zero lexicographically by their rows
    starts = [1, 1 + d1, 1 + d1 + d2, n]
    for c in C:
        for i in range(starts[c], starts[c + 1]):
            clauses.append([col(0, i, c)])
        for i in range(starts[c], starts[c + 1] - 1):
            pre = []
            for j in range(1, n):
                if j in (i, i + 1):
                    continue
                for x in C:
                    for y in range(x):
                        clauses.append(pre + [-col(i, j, x), -col(i + 1, j, y)])
                b = p.id(("equal", i, j))
                for x in C:
                    clauses.append([-col(i, j, x), -col(i + 1, j, x), -b])
                pre = pre + [b]
    path = Path(sys.argv[2]) / f"{a}-{d1}-{d2}-{d3}.cnf"
    with path.open("w") as out:
        print("p cnf", p.top, len(clauses), file=out)
        for clause in clauses:
            print(*clause, 0, file=out)


for d1 in range((n - 1) // 3, -1, -1):
    for d2 in range((n - 1 - d1) // 2, d1 - 1, -1):
        encode(d1, d2, n - 1 - d1 - d2)
