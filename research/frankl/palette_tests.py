"""Exact arithmetic diagnostics for the two-box families. No solver or Lean input."""
from collections import Counter
from fractions import Fraction
from itertools import product


def counts(s, k):
    return ((s+1)**k + s**k, (1-s)*(s+1)**(k-1)+s**k, (s+1)**(k-1)-2)


def check(d, k):
    s = 1 << d
    R = sum(1 << (i*(d+1)+d) for i in range(k))
    x = 1 << (k*(d+1))
    def stack(v):
        return sum(t << ((d+1)*i) for i, t in enumerate(v))
    low = {stack(v) for v in product([*range(s), 2*s-1], repeat=k)}
    high = {stack(v) for v in product(range(s, 2*s), repeat=k)}
    P = low | high
    assert low & high == {x-1}
    B = {0, R}
    F = {(a | x) for a in P-{0}} | B
    assert {a & ~x for a in F} == P and {a for a in F if not a & x} == B
    assert all(a == 0 or a.bit_count() >= 2 for a in F)
    if len(F) <= 4500:
        assert all(a | b in F for a in F for b in F)
    N, red, blue = counts(s, k)
    assert N == len(F) and 2*sum(bool(x & a) for a in F)-N == N-4
    for i in range(k*(d+1)):
        y = 1 << i
        f = 2*sum(bool(y & a) for a in F)-N
        assert f == (red if y & R else blue)
        if not y & R:
            assert all(a | y in P for a in P)

    # Encode the first red and ordinary coordinates by s and 1.
    def add_red(a):
        return a | s if (a | s) & R == R else a | (2*s-1)

    red_load = Counter(add_red(a) for a in P if not a & s)
    blue_load = Counter(a | 1 for a in P if not a & 1)
    assert red_load.keys() <= P and blue_load.keys() <= P
    assert max(red_load.values()) <= s and max(blue_load.values()) == 1
    spare = {R | t for t in range(s)}
    assert len(spare) == s and spare <= high
    for a in P:
        if a in high:
            assert red_load[a] <= 1
        balance = int(bool(a & s))-red_load[a]+(s-1)*(int(bool(a & 1))-blue_load[a])
        assert balance >= int(a in spare)

    def coeff(a):
        return (1 if a & s else -1) + (s-1)*(1 if a & 1 else -1)
    # Each weight is nonnegative and inclusion-monotone.
    for w in (lambda a: 1, int.bit_count, lambda a: (a & R) == R,
              lambda a: a, lambda a: (a & (x | 3)) != 0, lambda a: 2**a.bit_count()):
        proj = sum(coeff(a)*w(a | x if a else 0) for a in P)
        orig = sum(coeff(a)*w(a) for a in F)
        assert proj >= s*w(R | x) and orig >= 2*w(R)
        assert orig == proj + (2-s)*w(R)
    print(d, k, N, red, blue, red+(s-1)*blue)
    return N


print('d k rows red ordinary red+(s-1)*ordinary')
sizes = [check(d,k) for d in range(1,5) for k in range(2,6) if (1 << d)**k < 140000]
print(len(sizes), 'families,', sum(sizes), 'rows,', 6*len(sizes), 'weighted tests')
assert counts(4, 5) == (4149, -851, 623)
print('Formula checks at and above the threshold')
for d in range(1, 9):
    s = 1 << d
    t = Fraction(1, s)
    u = t + Fraction(1, 100*s)
    k = 2
    while True:
        _, r, b = counts(s, k)
        assert t*r + (1-t)*b >= 2*t
        if u*r + (1-u)*b < 0:
            print('d', d, 'share', str(u), 'fails at k', k)
            break
        k += 1
        assert k < 5000
