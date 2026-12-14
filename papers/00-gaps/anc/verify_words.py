#!/usr/bin/env python3
"""Enclose each gap frequency by counting its bit pattern directly.

Uses the one-bit means of Theorem 1 and their invariance in Lemma 3. No pair
correlation, gap sum rule, or theta series is used. Run with Python 3.9+.
"""
from collections import Counter
from fractions import Fraction

DEPTH = 42
REPORTED = ("0.250000000000", "0.309049753393", "0.215233826547",
            "0.142383086726", "0.083333333333")


def restrict_to_digit(constraints, digit):
    """Substitute n = 3m + digit, and take one step for each bit.

    A triple (a, b, value) requires x[a*n + b] == value. Return None
    when the requirements contradict one another. Return the empty
    tuple if all requirements hold throughout the new residue class.
    """
    reduced = {}
    for a, b, value in constraints:
        quotient, remainder = divmod(a*digit + b, 3)
        if remainder == 0:
            if value == 1:
                return None
            continue
        if remainder == 1:
            index = (a, quotient)
        else:
            index = (2*a, 2*quotient + 1)
        wanted = 1 - value
        if index in reduced and reduced[index] != wanted:
            return None
        reduced[index] = wanted
    return tuple(sorted((a, b, bit) for (a, b), bit in reduced.items()))


def enclose(d, depth):
    """Start with word 1, d-1 zeros, 1. Count gaps by their left end."""
    pattern = tuple((1, j, int(j == 0 or j == d)) for j in range(d+1))
    pending = Counter({pattern: 1})
    numerator = 0
    for _ in range(depth):
        # Densities are stored in units of 1/(5*3**t) at level t.
        numerator *= 3
        following = Counter()
        for constraints, copies in pending.items():
            for digit in range(3):
                child = restrict_to_digit(constraints, digit)
                if child is None:
                    continue
                if len(child) == 0:
                    numerator += 5*copies
                elif len(child) == 1:
                    # All slopes are powers of 2. By Theorem 1 and Lemma 3 the frequency
                    # of a one is 2/5 and of a zero is 3/5 on each form.
                    bit = child[0][2]
                    numerator += (2 if bit else 3)*copies
                else:
                    following[child] += copies
        pending = following

    # Each pending class contributes between 0 and 1/3**depth.
    # Divide both densities of starting positions by p = 2/5.
    unknown = sum(pending.values())
    denominator = 2*3**depth
    low = Fraction(numerator, denominator)
    high = Fraction(numerator + 5*unknown, denominator)
    return unknown, (low, high)


def main():
    for d, printed in enumerate(REPORTED, 1):
        unknown, (low, high) = enclose(d, DEPTH)
        if unknown != (1, 36445, 72892, 36445, 1)[d-1]:
            raise ArithmeticError("Unexpected number of undecided classes")
        if high-low >= Fraction(167, 10**17):
            raise ArithmeticError("Enclosure too wide")
        target = Fraction(printed)
        if max(abs(low-target), abs(high-target)) >= Fraction(1, 2*10**12):
            raise ArithmeticError(f"Rounding for d = {d} is not certified")
        print(f"Gap {d}: {unknown} undecided, [{low}, {high}] gives {printed}")
    print("All five word counts confirm the reported rounding.")


if __name__ == "__main__":
    main()
