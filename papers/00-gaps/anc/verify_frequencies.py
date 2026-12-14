#!/usr/bin/env python3
"""Compute rigorous enclosures for the limiting gap frequencies, twice.

No external modules, input data, random seeds or network are needed.
Usage: python3 verify_frequencies.py
All equalities and bounds are checked with integers and fractions.
"""
from collections import Counter
from fractions import Fraction as F

DEPTH = 36


def require(test, description):
    if not test:
        raise ArithmeticError(description)


def affine_counts(depth):
    """Expand affine pairs, retaining the multiplicities of repeated nodes."""
    current = Counter({(1, 1, 2, 1): 1})
    for _ in range(depth):
        remaining = Counter()
        diagonal = 0
        for (a, b, c, d), weight in current.items():
            for r in range(3):
                j, k = a*r + b, c*r + d
                u, v = j % 3, k % 3
                if not u or not v:
                    continue
                pair = u*a, (u*j-1)//3, v*c, (v*k-1)//3
                if pair[:2] == pair[2:]:
                    diagonal += weight
                else:
                    remaining[pair] += weight
        current = remaining
        yield sum(current.values()), diagonal


def iterate(n, t):
    """Run the integer recursion directly, returning None on an early stop."""
    for _ in range(t):
        m, r = divmod(n, 3)
        if r == 0:
            return None
        n = m if r == 1 else 2*m+1
    return n


def lifted_counts(depth):
    """A separate check using actual integers in each surviving residue class.

    For n = r + 3^t m, after t successful steps each residual argument
    is affine in m. Equality at m=0 and m=1 detects identical maps.
    No polynomial coefficients from affine_counts are used here.
    """
    residues = [0]
    modulus = 1
    for t in range(1, depth+1):
        next_residues = []
        diagonal = 0
        new_modulus = 3*modulus
        for r in residues:
            for n in (r, r+modulus, r+2*modulus):
                x0, y0 = iterate(n+1, t), iterate(2*n+1, t)
                if x0 is None or y0 is None:
                    continue
                if x0 == y0:
                    n1 = n + new_modulus
                    if iterate(n1+1, t) == iterate(2*n1+1, t):
                        diagonal += 1
                        continue
                next_residues.append(n)
        residues = next_residues
        modulus = new_modulus
        yield len(residues), diagonal


def gap_vector(theta):
    return (F(1,4), F(1,6)+theta, F(1,2)-2*theta, theta, F(1,12))


def main():
    data = list(affine_counts(DEPTH))
    require(data == list(lifted_counts(DEPTH)), "the two counts disagree")
    numerator = 0
    print("depth  active  diagonal  numerator")
    for t, (active, diagonal) in enumerate(data, 1):
        numerator = 3*numerator + active + 3*diagonal
        print(f"{t:5d} {active:7d} {diagonal:9d} {numerator:19d}")
    require((numerator, active) == (128225624847894056, 8843), "paper certificate")
    # theta = (5/6) C(n+1,2n+1); the unexpanded 5C is in [0,2].
    low = F(numerator, 6*3**DEPTH)
    high = F(numerator + 2*active, 6*3**DEPTH)
    print("theta in [", low, ",", high, "]")
    for vector in (gap_vector(low), gap_vector(high)):
        require(sum(vector) == 1, "normalization")
        require(sum(i*x for i, x in enumerate(vector, 1)) == F(5, 2), "mean gap")
    # These decimals are rational numbers. Do not use binary floating point.
    reported = ("0.250000000000", "0.309049753393", "0.215233826547",
                "0.142383086726", "0.083333333333")
    for i, (a, b, s) in enumerate(zip(gap_vector(low), gap_vector(high), reported), 1):
        error = max(abs(a-F(s)), abs(b-F(s)))
        require(error < F(1, 2*10**12), f"rounding for gap {i}")
        print(f"Gap {i}: {s} (absolute error < 0.0000000000005)")
    print("Both depth counts and all rational bounds agree.")


if __name__ == "__main__":
    main()
