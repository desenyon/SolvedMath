#!/usr/bin/env python3
"""Checks for A Dominant Root Does Not Ensure Rationality in Stanley's Coefficient Problem.

Python 3.9+, standard library only. Run python3 verify.py without -O.
Finite checks illustrate the article and do not replace the proofs.
"""
from collections import Counter
from itertools import accumulate


def multiply(coeffs, weight, q):
    """Direct multiplication by 1+x^weight+...+x^((q-1)*weight)."""
    out = [0] * (len(coeffs) + (q-1)*weight)
    for a in range(q):
        offset = a * weight
        for t, c in enumerate(coeffs):
            out[t+offset] += c
    return out


def ceiling_power(q, lower):
    exponent, x = 0, 1
    while x < lower:
        exponent += 1
        x *= q
    return exponent, x


def make_prefix(q, k):
    """Build the initial polynomial in the prescribed-coefficient proof."""
    a, U = ceiling_power(q, 16*k*k)
    b, V = ceiling_power(q, 16*k)
    L = (U+k-1)//k
    if ceiling_power(q, L)[1] == L:
        L += 1
    factors = sorted([q**i for i in range(a)] + [L*q**i for i in range(b)])
    assert len(set(factors)) == len(factors)
    terms = [1]
    for w in factors:
        terms = multiply(terms, w, q)
    assert len(terms) == U+(V-1)*L
    freq = Counter(terms)
    assert 2*freq[k] > len(terms)
    return freq


def count_product(base_freq, prefix_freq, k):
    """Coefficient counts for D(x) Q(x^M), by counting each pair of factors."""
    return sum(count * prefix_freq[k//c] for c, count in base_freq.items()
               if c and k % c == 0)


def check_dominant(q, limit):
    prefixes = {k: make_prefix(q, k) for k in range(1, 7)}
    prev = Counter({1: 1})
    last, w, coeffs = 0, 1, [1]
    s0, s1 = 2, 1
    trace = []
    for n in range(1, limit+1):
        h = 0
        if n > 8:
            h = s1
            s0, s1 = s1, s1 - 2*s0
        exponent = w - h
        trace.append(exponent)
        if n >= 12:  # Numerator of the exponent series has degree 11.
            assert exponent == ((q+1)*trace[-2] - (q+2)*trace[-3]
                                + 2*q*trace[-4])
        assert exponent > last
        last = exponent
        w += (q-1)*exponent
        coeffs = multiply(coeffs, exponent, q)
        assert w == len(coeffs)
        assert coeffs == coeffs[::-1]
        # All prefix lengths, not merely the ones used in actual overlaps.
        assert all(4*errors < i for i, errors in
                   enumerate(accumulate(c != 1 for c in coeffs), 1))
        cur = Counter(coeffs)
        assert sum(c*m for c, m in cur.items()) == q**n
        assert (q*prev[1] == cur[1]) == (h <= 0)
        for k, pref in prefixes.items():
            diff = q*count_product(prev, pref, k) - count_product(cur, pref, k)
            assert diff >= 0 and ((diff == 0) == (h <= 0))
        prev = cur
    if q == 2:
        assert trace[8:12] == [255, 514, 1030, 2054]
    print(f"Dominant root {q}: all prefix lengths through n={limit}, k=1,...,6 passed.")


def sparse_points(q, B, v):
    terms = [0]
    for i in range(v):
        terms = [t + a*B**i for a in range(q) for t in terms]
    return terms


def windows(points, L):
    """Count the integer steps during which exactly k intervals cover the endpoint."""
    jumps = Counter()
    for t in points:
        jumps[t] += 1
        jumps[t+L] -= 1
    hist = Counter()
    height = last = 0
    for right in sorted(jumps):
        hist[height] += right-last
        last = right
        height += jumps[right]
    assert height == 0
    return +hist  # Drop zero entries for Counter equality on Python 3.9.


def check_words():
    table = {
        8:(2, 6, 6, 20, 4), 10:(4, 8, 4, 20, 4), 12:(4, 8, 4, 20, 4),
        14:(4, 8, 4, 32, 16), 16:(8, 16, 8, 40, 8),
        18:(8, 16, 8, 40, 8), 20:(16, 32, 16, 80, 16)
    }
    comparisons = direct = 0
    for q, B, vmax in [(2, 3, 12), (2, 4, 9), (2, 7, 8), (3, 4, 8),
                        (3, 9, 7), (4, 5, 6), (4, 8, 6)]:
        for v in range(1, vmax+1):
            S = sparse_points(q, B, v)
            assert len(S) == q**v and S == sorted(set(S))
            for u in range(1, 17):
                L = q**u
                counts = windows(S, L)
                assert sum(i*f for i, f in counts.items()) == L*q**v
                if S[-1]+L <= 45000:
                    poly = [1]
                    for exp in [q**a for a in range(u)] + [B**b for b in range(v)]:
                        poly = multiply(poly, exp, q)
                    assert Counter(poly) == counts
                    direct += 1
                if (q, B) == (2, 3) and u == v and 2*u in table:
                    assert tuple(counts[k] for k in range(1, 6)) == table[2*u]
                # Evaluate the ceiling without floating-point logarithms.
                h = 0
                while (B-q)*B**h < (B-1)*L:
                    h += 1
                gap = ((B-q)*B**(h-1)+q-1)//(B-1)
                for k in range(1, min(26, len(S))):
                    t0 = ceiling_power(q, k+1)[0]
                    D = (q-1)*(B**t0-1)//(B-1)
                    if min(h, v) < t0 or L <= 2*D or gap+2*D > L:
                        continue
                    delta = S[k] - S[k-1]
                    expected = 2*delta*q**max(0, v-h)
                    assert counts[k] == expected, (q,B,u,v,k,expected,counts[k])
                    comparisons += 1
    print(f"Interleavings: {direct} full polynomials match the window method.")
    print(f"All {comparisons} counts meeting the explicit separation conditions agree.")
    print("All printed example counts reproduced.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    for radix, end in [(2, 19), (3, 12), (4, 10)]:
        check_dominant(radix, end)
    check_words()
