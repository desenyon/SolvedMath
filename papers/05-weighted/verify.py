#!/usr/bin/env python3
"""Reproduce the finite certificates and cross-check the weighted examples.

Run with Python 3.9 or newer. No third-party modules or network are needed.
Use python3 verify.py for every check, or python3 verify.py 1 2 4 0
for an exact graph calculation of lambda at (u,v,k,c)=(1,2,4,0).
The state space and computation time can grow rapidly with the shift k.
"""
from collections import deque
from fractions import Fraction
from itertools import product
import sys


def require(condition, message):
    if not condition:
        raise ArithmeticError(message)


def direct(u, v, k, c, count):
    """Construct the actual lists, without using any jump formula."""
    a, b, pending = [], [], deque()
    candidate = 1
    for i in range(count):
        while len(b) <= i+k:
            if pending and pending[0] == candidate:
                pending.popleft()
            else:
                b.append(candidate)
            candidate += 1
        term = u*b[i] + v*b[i+k] + c
        require(term > b[-1] and (not a or term > a[-1]), "complement step")
        a.append(term)
        pending.append(term)
    return a, b


def edges(word, u, v, k):
    """List child words and weights in order of s, starting at zero."""
    gaps = [u+v-1 + u*x + v*y for x, y in zip(word, word[k:])]
    output = tuple(int(j == g-1) for g in gaps for j in range(g))
    result = []
    for s in range(gaps[0]):
        child = output[s:s+len(word)]
        require(len(child) == len(word), "child too short")
        result.append((child, v*sum(child[:k])-s))
    return result


def binary_number(word):
    return int(''.join(str(bit) for bit in word), 2)


def certificate(u, v):
    """Exhaust all 34 seven-bit words with no consecutive ones."""
    if (u, v) == (1, 2):
        ones, twos = {17, 18, 20, 33, 34, 80, 81, 82}, set()
        target, other, s0, s1, a, b = 40, 18, 1, 0, 1, 2
        expected = [1, 7, 21, 30, 34]
        checks = 298
    else:
        require((u, v) == (2, 1), "certificate weights")
        ones, twos = {5, 9, 10, 18, 20, 33, 34, 36}, {17}
        target, other, s0, s1, a, b = 72, 21, 2, 1, -1, 0
        expected = [1, 5, 18, 28, 34]
        checks = 313
    graph = {}
    for w in product((0, 1), repeat=7):
        if any(i*j for i, j in zip(w, w[1:])):
            continue
        graph[binary_number(w)] = [(binary_number(y), val)
                                   for y, val in edges(w, u, v, 3)]
    require(len(graph) == 34 and (ones | twos) <= graph.keys(), "word list")
    potential = {x: int(x in ones) + 2*int(x in twos) for x in graph}
    total = 0
    for x in graph:
        for y, first in graph[x]:
            for z, second in graph[y]:
                require(second-first+potential[x]-potential[z] <= 1, "potential")
                total += 1
    require(total == checks, "transition count")
    require(graph[target][s0] == (other, a) and graph[other][s1] == (target, b)
            and b-a == 1, "attaining loop")
    reached = {target}
    sizes = [1]
    for _ in range(4):
        reached = reached | {x for x in graph if any(y in reached for y, _ in graph[x])}
        sizes.append(len(reached))
    require(sizes == expected, "reverse reachability")
    print(f"q=k=3, (u,v)=({u},{v}): {total} pairs, reachability {sizes}, lambda=1/2")


def coefficient(u, v, k, c):
    """Build only reachable states, then compute the largest cycle mean.

    With m vertices the maximum weight of any walk of length i ending
    at x is L[i,x], with L[0,x]=0 at every vertex. The maximum version
    of Karp's formula gives max_x min_{i<m} (L[m,x]-L[i,x])/(m-i).
    A missing entry denotes minus infinity. All division is rational.
    """
    q = u+v
    if min(u, v, k) < 1 or q < 3 or c < 2-q-(v-1)*k:
        raise ValueError("Parameters outside the hypotheses of the paper")
    radius = 1 + (k*(q-1) + q-3)//(q-2)
    p0 = q+v*k+c-1
    _, b = direct(u, v, k, c, p0+radius)
    z = [0] + [int(b[j] == b[j-1]+2) for j in range(1, len(b))]
    roots = {tuple(z[i+1:i+radius+1]) for i in range(p0)}
    queue, vertices, graph = deque(roots), set(roots), {}
    while queue:
        x = queue.popleft()
        graph[x] = edges(x, u, v, k)
        for y, _ in graph[x]:
            if y not in vertices:
                vertices.add(y)
                queue.append(y)
    pairs = [(x, z, b-a) for x in graph
             for y, a in graph[x] for z, b in graph[y]]
    m = len(vertices)
    dp = [dict.fromkeys(vertices, 0)]
    for _ in range(m):
        previous, row = dp[-1], {}
        for x, z, val in pairs:
            if x not in previous:
                continue
            w = previous[x]+val
            if z not in row or w > row[z]:
                row[z] = w
        dp.append(row)
    gamma = max(min(Fraction(dp[m][x]-dp[i][x], m-i)
                    for i in range(m) if x in dp[i]) for x in dp[m])
    t, r = divmod(k, q-1)
    require(gamma >= max(0, q-1-t-min(u, v, r, q-r)), "general lower bound")
    if k < q:
        require(gamma == q-1-k+max(0, k-u)+max(0, k-v), "short-shift formula")
    if k == q == 3:
        require(gamma == 1, "q=k=3 formula")
    return gamma/2


def sample(u, v, k, c, n=100000):
    q = u+v
    a, b = direct(u, v, k, c, n+1)
    if (u, v, k, c) == (1, 2, 1, 0):
        require(a[:9] == [5, 8, 11, 16, 20, 25, 29, 34, 38], "first list")
        require(b[:9] == [1, 2, 3, 4, 6, 7, 9, 10, 12], "second list")
    d = [x-(q+1)*i for i, x in enumerate(a)]
    p = [x-i-1 for i, x in enumerate(a)]
    z = [0]*len(b)
    for jump in p:
        if jump < len(b):
            z[jump] = 1
    f, total = [], 0
    for i, bit in enumerate(z):
        total += bit
        f.append(total)
        require(b[i] == i+1+total, "B counting formula")
    constant = q+v*k+c
    for i in range(n+1):
        require(d[i] == constant+u*f[i]+v*f[i+k]-i, "D counting formula")
        if i < n:
            gap = q-1+u*z[i+1]+v*z[i+k+1]
            require(p[i+1]-p[i] == gap, "jump distance")
            for j in range(p[i], min(p[i+1], n+1)):
                weight = v*(f[j+k]-f[j])-(j-p[i])
                require(d[j] == constant+q+1-d[i]+weight, "reflection")
    return min(d), max(d), a[0]


def main():
    if len(sys.argv) == 5:
        print("lambda =", coefficient(*map(int, sys.argv[1:])))
        return
    if len(sys.argv) != 1:
        raise SystemExit("Usage: python3 verify.py [u v k c]")
    certificate(1, 2)
    certificate(2, 1)
    table5 = [(1, v, 1, 0) for v in range(2, 6)] + [
        (u, 1, 1, 0) for u in range(2, 6)] + [
        (2, 3, 1, 0), (3, 2, 1, 0), (2, 2, 1, 0), (3, 3, 1, 0)]
    table6 = [(1, 2, 1, -2), (1, 2, 2, -3), (1, 2, 3, -4),
              (2, 1, 1, -1), (2, 2, 1, -3), (2, 2, 2, -4),
              (2, 1, 3, -1), (3, 3, 1, -6), (3, 3, 2, -8), (3, 3, 3, -10)]
    expected = [(-1, 10), (-3, 15), (-5, 18), (-5, 23),
                (-1, 9), (-3, 13), (-6, 15), (-6, 19),
                (-6, 17), (-6, 16), (-3, 14), (-5, 21),
                (-2, 9), (-1, 10), (0, 10), (-2, 8), (-5, 12),
                (0, 9), (0, 10), (-9, 17), (-5, 15), (-1, 13)]
    results = []
    print("Table   u   v   k    c     min    max    a0   lambda")
    for table, rows in [(5, table5), (6, table6)]:
        for u, v, k, c in rows:
            lo, hi, first = sample(u, v, k, c)
            results.append((lo, hi))
            value = coefficient(u, v, k, c)
            require(value > 0, "positive coefficient")
            print(f"{table:5d}{u:4d}{v:4d}{k:4d}{c:5d}{lo:8d}{hi:7d}{first:6d}   {value}")
    require(results == expected, "source tables through 100000")
    print("All finite checks passed.")


if __name__ == "__main__":
    main()
