#!/usr/bin/env python3
"""Finite checks for Gap frequencies in a complementary sequence of Kimberling and Moses.

Run with Python 3.9 or later:  python3 verify_sequences.py
For a shorter run:             python3 verify_sequences.py 10000
Only the standard library is needed. No data are downloaded. The proofs do
not rely on these tests. Run with assertions enabled.
"""
from array import array
from collections import Counter, deque
from math import gcd
import sys


def direct(h, k, g, length):
    """Build A,B from complementation alone, through the given number of A entries.

    Pending A entries are in increasing order. Before computing A[n] we
    can fill B up to g*k*n, because A[n] exceeds B[g*k*n]. No future A
    term can appear among these B entries.
    """
    a, b = array("Q"), array("Q")
    pending = deque()
    candidate = 1
    for n in range(length):
        while len(b) <= g*k*n:
            if pending and pending[0] == candidate:
                pending.popleft()
            else:
                b.append(candidate)
            candidate += 1
        an = b[g*h*n] + b[g*k*n] + g - 1
        assert an > b[-1] and (not a or an > a[-1])
        a.append(an)
        pending.append(an)
    return a, b


def bits(length):
    """Special recurrence, independent of the greedy construction."""
    x = bytearray(length)
    for n in range(length):
        m, j = divmod(n, 3)
        if j == 1:
            x[n] = 1 - x[m]
        elif j == 2:
            x[n] = 1 - x[2*m+1]
    return x


def family(h, k, length):
    q = h+k
    x = bytearray(length)
    for n in range(length):
        j = h*n % q
        if j == 1:
            x[n] = 1 - x[h*n//q]
        elif j == q-1:
            x[n] = 1 - x[k*n//q]
        elif j != 0:
            x[n] = 1
    return x


def check_family():
    tested = 0
    for k in range(2, 10):
        for h in range(1, k):
            q = h+k
            x = family(h, k, 1000)
            if gcd(h, k) > 1:
                period = q//gcd(h, k)
                assert all(v == int(n % period != 0) for n, v in enumerate(x))
            for g in (1, 2, 3, 5):
                a, b = direct(h, k, g, len(x))
                width = g*q+1
                assert all(an == width*n+g+1+x[n] for n, an in enumerate(a))
                for t, bt in enumerate(b):
                    m, j = divmod(t, g*q)
                    extra = 1 if j < g else (2-x[m] if j == g else 2)
                    assert bt == width*m+j+extra
                tested += 1
    print(f"Family checked for {tested} parameter triples, 1000 A terms each.")


def check_periods():
    # H,K are the two parameters in the original Conjecture 6.
    for h, k in [(2, 2), (3, 2), (4, 7)]:
        a, b = direct(h, h*k, 1, 4000)
        s = k + 1
        modulus, shift = s*(h*s+1), h*s*s
        assert all(an == (h*s+1)*i + 3 - int(i % s == 0) for i, an in enumerate(a))
        assert all(b[j+shift] == b[j]+modulus for j in range(len(b)-shift))
        if (h, k) == (2, 2):
            assert b[19]-b[18] == 2 and b[6]-b[5] == 1
        if (h, k) == (3, 2):
            assert a[3] % 24 not in a[:3]
    print("Checked the two counterexamples and the corrected period formulas.")


def main(n):
    if not __debug__:
        raise SystemExit("Run without -O so that assertions are enabled.")
    if n < 74:
        raise SystemExit("Use at least 74 positions to include the first gap of five.")
    # The final s index is 3*(n-1)+1. The direct method produces B up
    # to index 2*(length-1). Use exactly enough A entries to cover it.
    length = (3*n-1)//2+1
    a, b = direct(1, 2, 1, length)
    x = bits(length)
    assert all(an == 4*i+2+x[i] for i, an in enumerate(a))
    assert all(b[3*i+1] == 4*i+3-x[i] for i in range(n))
    marks = [i for i in range(n) if b[3*i+1] == 4*i+2]
    first, gaps = {}, Counter()
    for i, j in zip(marks, marks[1:]):
        gaps[j-i] += 1
        first.setdefault(j-i, (i+1, j+1))
    assert first == {1:(14, 15), 2:(6, 8), 3:(8, 11), 4:(2, 6), 5:(69, 74)}
    assert all(x[i] for i in range(n) if i % 9 in (1, 5))
    assert b[43] == 58
    if n == 1_000_000:
        assert len(marks) == 400_036
        assert gaps == {1:99_985, 2:123_660, 3:86_150, 4:56_958, 5:33_282}
    print(f"Checked {n:,} middle B entries against the recurrence.")
    print("First 15 marked positions (one-based):", [i+1 for i in marks[:15]])
    print(f"Marked: {len(marks):,}/{n:,} = {len(marks)/n:.9f}")
    for d in sorted(gaps):
        print(f"Gap {d}: {gaps[d]:,} ({gaps[d]/(len(marks)-1):.9f}), first at {first[d]}")
    del a, b, marks
    other, _ = direct(1, 2, 2, n)
    assert all(val == 7*i+3+x[i] for i, val in enumerate(other))
    print(f"Checked {n:,} terms of the shifted equation.")
    check_family()
    check_periods()
    print("All finite checks passed.")


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 1_000_000)
