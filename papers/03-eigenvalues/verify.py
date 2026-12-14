#!/usr/bin/env python3
"""Run python3 verify.py. Exact checks need only Python 3.9+.

If NumPy is available, the program also checks actual graph spectra
numerically. Finite tests do not replace the proof in main.tex.
"""
from fractions import Fraction as F
from math import ceil, sqrt


def check(condition):
    if not condition:
        raise AssertionError("verification failed")


def between(u, a, v):
    """Prove log_2(u)<a<sqrt(v) using exact powers, for positive arguments."""
    check(u > 0 and a > 0 and u ** a.denominator < 2 ** a.numerator)
    check(a * a < v)


def constants():
    for k, a in [(5, F(7, 3)), (6, F(13, 5)), (7, F(31, 11)), (11, F(45, 13))]:
        between(k, a, k + 1)
    for k, a, b in [(9, F(117, 37), F(317, 100)), (10, F(63, 19), F(103, 31))]:
        between(k - F(1, 20), a, k + 1)
        between(k, b, k + 1 + F(1, 20))
    print("All eight logarithm comparisons verified by integer powers.")


def vector_tests():
    # Integer vectors avoid normalizing coordinates using square roots.
    # The 2 by 2 matrix below is an unnormalized Gram matrix of
    # L - (k+1+c) I on the two chosen vectors.
    tests = 0
    for k in range(3, 101):
        c = F(1, 2*k)
        threshold = k + 1 + c
        check((1 - c) / (k + 1) > c)
        check((1 - c) / k > c)
        # A complete component with the chosen boundary endpoint of value k.
        f_norm_sq = k*k + k
        f_energy = k * (k+1)**2
        ff = f_energy + k*k - threshold * f_norm_sq
        check(ff > 0)
        # The other vector is either the star on k+1 leaves or a pair of
        # adjacent degree-k vertices with at least one private neighbor each.
        star = [k + 1] + [-1] * (k + 1)
        candidates = [(star, [(0, i) for i in range(1, k + 2)])]
        for common in range(k - 1):
            shared = list(range(4, 4 + common))
            a = 4 + common
            t = k - 2 - common
            only_left, only_right = list(range(a, a+t)), list(range(a+t, a+2*t))
            z = [k, -k, -1, 1] + [0] * (common + 2*t)
            edges = ([(0, 1), (0, 2), (1, 3)] +
                     [(0, i) for i in shared + only_left] +
                     [(1, i) for i in shared + only_right])
            candidates.append((z, edges))
        for z, edges in candidates:
            energy = sum((z[i] - z[j])**2 for i, j in edges)
            norm_sq = sum(x*x for x in z)
            check(energy > threshold * norm_sq)
            for end in set(z) | {0}:
                zz = energy + end*end - threshold * norm_sq
                fz = -k * end
                check(ff * zz - fz**2 > 0)
                tests += 1
                if z[0] == k and end == k:
                    expected = F(k**3 - 3*k*k + 1, 4*k*k*(k*k+1))
                    check((ff * zz - fz**2) / (f_norm_sq * norm_sq) == expected)
    print(f"{tests} exact two-vector tests passed for 3 <= k <= 100.")


def numerical_checks():
    try:
        import numpy as np
    except ImportError:
        print("NumPy unavailable, optional spectral checks skipped.")
        return

    def inspect(A):
        L = np.diag(A.sum(axis=1)) - A
        a, b = np.linalg.eigvalsh(A)[-2], np.linalg.eigvalsh(L)[-2]
        eps = 1e-8
        check(a <= 2**sqrt(max(0.0, b)) + eps)
        if a > eps:
            k = ceil(a - eps)
            check(b + eps >= k + 1)
            if k >= 3:
                check(b - a - 1 + eps >= 1/(2*k))
                if a > k - 1/(2*k) + eps:
                    check(b + eps >= k + 1 + 1/(2*k))
        return a, b

    # Examples near the two exceptional integer thresholds. Modify a pair
    # of cliques by adding a path between them and deleting up to two edges.
    count = 0
    for k in range(3, 26):
        n = k+1
        for length in range(1, 5):
            for missing in range(3):
                A = np.zeros((2*n + length - 1,) * 2)
                for start in (0, n):
                    A[start:start+n, start:start+n] = np.ones((n, n)) - np.eye(n)
                for u in range(missing):
                    A[u*n+1, u*n+2] = A[u*n+2, u*n+1] = 0
                path = [0, *range(2*n, len(A)), n]
                for i, j in zip(path, path[1:]):
                    A[i, j] = A[j, i] = 1
                a, b = inspect(A)
                if length == 1 and missing == 0:
                    check(abs(b-(k+1)) < 1e-8)
                    check(abs(b-a-1-2/(k+2+sqrt((k+2)**2-4))) < 1e-8)
                count += 1
    print(f"Direct matrix checks passed on {count} paired-clique variants.")

    rng = np.random.default_rng(118975)
    for j in range(500):
        size = int(rng.integers(8, 55))
        p = rng.uniform(0.05, 0.95)
        A = np.triu((rng.random((size, size)) < p).astype(float), 1)
        # The spanning path enforces connectedness independently of p.
        for i in range(1, size):
            A[i-1, i] = 1
        inspect(A + A.T)
    print("Direct matrix checks passed on 500 seeded connected graphs.")


if __name__ == "__main__":
    constants()
    vector_tests()
    numerical_checks()
