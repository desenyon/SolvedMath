#!/usr/bin/env python3
"""Periodic bounds for the shifted complementary equation, Python 3.9+.

Run python3 periods.py. Only the standard library is needed. All checks and all period computations are integral.
"""
from bisect import bisect_right
from math import isqrt


def require(condition):
    if not condition:
        raise ArithmeticError("periodic certificate failed")


def prefix(k):
    """Compute Y_0 through Y_{7k} using the increasing list T of down steps."""
    down, y = [], []
    for i in range(7*k + 1):
        # T_i >= k+i+1, so all down steps counted at i or i+k are known.
        value = k - i + bisect_right(down, i) + bisect_right(down, i+k)
        t = 2*i + value + 1
        require(t >= k + i + 1 and (not down or down[-1] < t))
        down.append(t)
        y.append(value)
    return y


def transform(x, k):
    """Return one period of Q(X), with x[i] representing X_i."""
    d = len(x)
    require(k % (2*d) == d)
    f = [None] * (2*d)
    for i, value in enumerate(x):
        delta = x[(i+1) % d] - value
        require(-1 <= delta <= 1)
        # Fill the half-open interval [2i+X_i, 2(i+1)+X_{i+1}).
        for j in range(2+delta):
            pos = (2*i + value + j) % (2*d)
            require(f[pos] is None)
            f[pos] = value - int(j == 1)
    require(None not in f)
    doubled = [3*k - f[t] - f[t+d] for t in range(d)]
    require(all(v % 2 == 0 for v in doubled))
    require(sum(doubled) == d * (3*k + 1) - 2*sum(x))
    return tuple(v // 2 for v in doubled)


def certify(k):
    d = k & -k  # largest power of two dividing k
    ell = (isqrt(5*(k+1)**2) - k - 1) // 2
    y = prefix(k)
    lower = 2 if k == 4 else ell
    require(y[k] == ell and max(y) == y[0] == k and min(y) == lower)
    if k == 4:
        require(y.index(2) == 20)
    low = tuple(min(y[2*k+i::d]) for i in range(d))
    high = tuple(max(y[2*k+i::d]) for i in range(d))
    seen = {}
    while (low, high) not in seen:
        require(len(seen) < 1000)
        require(all(lower <= a <= b <= k for a, b in zip(low, high)))
        seen[low, high] = len(seen)
        low, high = transform(high, k), transform(low, k)
    start = seen[low, high]
    return len(seen), start, len(seen) - start


if __name__ == "__main__":
    counts = []
    for k in range(1, 1024):
        size, tail, cycle = certify(k)
        counts.append(size)
        print(f"k={k:4d}  distinct pairs={size:2d}  transient={tail:2d}  period={cycle:2d}")
    print(f"Verified {len(counts)} shifts and {sum(counts)} distinct pairs "
          f"counted by shift. Largest count per shift: {max(counts)}.")
