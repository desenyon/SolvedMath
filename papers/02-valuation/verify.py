#!/usr/bin/env python3
"""Check the complete residue table and compare with Kurkov's triangle.

Run python3 verify.py. Only the standard library is used (Python 3.9+).
The proof is in main.tex. The table verification below covers every
index by the periodicity argument in the paper. The finite tests are
additional consistency checks.
"""
from fractions import Fraction as F
from math import comb, factorial


def require(condition, explanation):
    if not condition:
        raise ArithmeticError(explanation)


def valuation(x):
    """2-adic valuation of a positive integer."""
    require(x > 0, "expected a positive term")
    return (x & -x).bit_length() - 1


def residue(x):
    """Reduction to Z/16Z for rationals with odd denominator."""
    x = F(x)
    require(x.denominator % 2, "nonintegral 2-adic coefficient")
    return (x.numerator * pow(x.denominator, -1, 16)) % 16


# The rows of Table 1 in the article.
R = (1, 0, 12, 15, 9, 8, 0, 7, 9, 0, 12, 15, 9, 8, 0, 15)
H = (0, 12, 3, 8, 12, 4, 3, 4, 8, 4, 3, 0, 4, 12, 11, 12)
S = (1, 2, 8, 7, 9, 10, 12, 7, 9, 2, 8, 7, 9, 10, 12, 15)
DELTA = (0, 1, 3, 0, 0, 1, 2, 0)


def check_table():
    # Generate tangent coefficients from t' = 1 + t^2.
    u = [F(1)]
    for k in range(1, 4):
        u.append(sum(u[a]*u[k-1-a] for a in range(k))/(2*k+1))
    require([residue(v) for v in u] == [1, 11, 14, 3], "tangent residues")
    # Check the cyclic table against each of the three recurrences.
    # Entries with negative indices are taken cyclically. Their
    # coefficients vanish modulo 16, so this also checks initialization.
    for i in range(16):
        c = {2: comb(i, 2)**2, 3: comb(i, 2)**2*(i-2)**2}
        rhs = (-i*(i+1)*(R[i] + 2*i*i*R[i-1]) + i*i*H[i-1]
               + 2*c[2]*R[i-2] + sum(c[k]*((2*k+1)*u[k]*R[i-k]
               + u[k-1]*S[i-k]) for k in (2, 3)))
        require(residue(rhs - (2*i+1)**2*H[i]) == 0, ("h", i))
        require(residue(R[i] + 2*i*i*R[i-1] + 4*H[i]) == S[i], ("s", i))
        rhs = (H[i] - i*R[i] - F((i-1)*i*i, 3)*R[i-1]
               - (4*i+2)*sum(c[k]*u[k]*R[i-k] for k in (2, 3)))
        require(residue(rhs) == R[(i+1) % 16], ("r", i+1))
        require(valuation(S[i]) == DELTA[i % 8], ("delta", i))
    print("The 16 residue columns and the return to r_16 ≡ 1 (mod 16) agree.")


def diagonal(limit):
    """Construct A_0 through A_limit by the defining integer triangle."""
    row = [1]
    diagonal_terms = [1]
    for n in range(1, limit+1):
        nxt = [0, row[-1]]
        for k in range(2, n+1):
            nxt.append(nxt[-1] + (n-2)*row[n-k])
        row = nxt
        diagonal_terms.append(row[-1])
    return diagonal_terms


def check_triangle(a):
    def weight(x):
        return bin(x).count("1")

    require(a[:10] == [1, 1, 1, 2, 8, 56, 640, 10960, 264640, 8581760],
            "initial values")
    for n, value in enumerate(a):
        i = (n-1)//2
        if n > 0:
            expected = 2*i - weight(i) if n % 2 else 2*i + DELTA[i % 8]
            require(valuation(value) == expected, ("theorem", n))
            # Separate evaluation of Luschny's piecewise rule (A402435).
            rule = (1 + weight(n) if n % 2 else
                    3 if n % 16 in (0, 2, 8, 10) else
                    2 if n % 16 in (4, 12) else 0 if n % 16 == 6 else 1)
            require(n+1-valuation(value) == rule, ("A402435", n))
        exponent = n - weight(n)
        require((2*value) % (1 << exponent) == 0, ("divisibility", n))
        odd = (2*value >> exponent) & 1
        require(bool(odd) == (n == 2 or (n >= 8 and weight(n) == 1)),
                ("odd quotient", n))
    print(f"Direct integer triangle checks passed through n = {len(a)-1}.")


def check_normalization(a, count):
    # Recover r and s from their definitions, independently of the
    # recurrence. Multiplication by the cosine series yields r.
    p = [F(a[j+1], factorial(j)**2) for j in range(2*count)]
    prev = 0
    for i in range(count):
        r = factorial(i)**2 * sum((-1)**j * p[2*i-2*j]/factorial(2*j)
                                 for j in range(i+1))
        s = factorial(i)**2 * p[2*i+1]
        h = (s-r-2*i*i*prev)/4
        k = i % 16
        require((residue(r), residue(h), residue(s)) == (R[k], H[k], S[k]),
                ("normalized terms", i))
        prev = r
    print(f"Exact rational reconstruction checks passed for {count} columns.")


if __name__ == "__main__":
    check_table()
    a = diagonal(512)
    check_triangle(a)
    check_normalization(a, 64)
