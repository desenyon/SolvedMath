#!/usr/bin/env python3
"""Finite checks for The first parity imbalance in words avoiding a single pattern.

Run with Python 3.9 or later, without -O. No third-party packages are needed.
A prefix automaton counts avoiding words by their digit sums, independently
of the autocorrelation series. Small cases are also counted by enumeration.
"""

from itertools import product


def avoiding_counts(word, b, limit):
    """Row n contains counts for each digit sum modulo b at length n."""
    m = len(word)
    alphabet = range(b)
    # State i means the longest suffix matching a prefix of word has length i.
    edges = []
    for i in range(m):
        for a in alphabet:
            text = word[:i] + (a,)
            j = len(text)
            while j and text[-j:] != word[:j]:
                j -= 1
            if j != m:
                edges.append((i, a, j))
    row = [[0] * b for i in range(m)]
    row[0][0] = 1
    for n in range(limit + 1):
        yield tuple(map(sum, zip(*row)))
        if n == limit:
            break
        new = [[0] * b for i in range(m)]
        for i, a, j in edges:
            for r, count in enumerate(row[i]):
                new[j][(r + a) % b] += count
        row = new


def is_power_of_unbordered(word):
    """Direct check of candidate roots, without using the period lemma."""
    for d in range(1, len(word) + 1):
        root = word[:d]
        if root * (len(word) // d) == word:
            if all(root[:i] != root[-i:] for i in range(1, d)):
                return True
    return False


def check(b, m_max, limit, exhaustive):
    nwords = balanced = sharp = 0
    for m in range(1, m_max + 1):
        largest = 0
        for w in product(range(b), repeat=m):
            nwords += 1
            rows = list(avoiding_counts(w, b, limit))
            if m <= 3:
                for n in range(exhaustive + 1):
                    counts = [0] * b
                    for u in product(range(b), repeat=n):
                        if all(u[i:i+m] != w for i in range(n-m+1)):
                            counts[sum(u) % b] += 1
                    assert tuple(counts) == rows[n], (w, n, counts, rows[n])
            periods = [i for i in range(1, m + 1) if w[i:] == w[:-i]]
            p = periods[0]
            q = next((i for i in periods if i % p), None)
            first = next((i for i, v in enumerate(rows) if max(v)-min(v) > 1), None)
            assert is_power_of_unbordered(w) == (q is None)
            if q is None:
                balanced += 1
                assert first is None, (w, first)
                continue
            assert m < p + q and first == m + p + q <= 3*m-1 <= limit, (w, first)
            largest = max(largest, first)
            sharp += int(first == 3*m-1)
            # The unique deficient residue is the sum of the three suffix sums.
            r = (sum(w) + sum(w[-p:]) + sum(w[-q:])) % b
            v = rows[first]
            assert all(c == max(v) - 2*(i == r) for i, c in enumerate(v)), (w, v)
        if m >= 3:
            assert largest == 3*m-1
    print(f"Base {b}, all patterns of lengths 1..{m_max}, dimensions 0..{limit}")
    print(f"  {nwords} patterns, {balanced} powers of unbordered words, "
          f"{sharp} attain the sharp bound.")
    print(f"  Direct enumeration for patterns of length <= 3 through dimension {exhaustive}.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O. This script uses assertions.")
    assert list(avoiding_counts((0, 1, 0), 2, 8))[-1] == (58, 56)
    check(2, 10, 36, 10)
    check(3, 6, 24, 7)
    check(4, 5, 20, 5)
    print("All comparisons passed.")
