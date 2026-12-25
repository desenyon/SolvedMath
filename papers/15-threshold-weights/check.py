"""Independent, exact checks of the finite construction. Run with python3."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product

def walsh(u, v):
    return (-1) ** (u & v).bit_count()

def run(d, B, K, h):
    # Colors are enumerated without using the Lean definition of a pair.
    masks = list(product(range(1 << h), repeat=d))
    masks.sort(key=lambda a: sum(i.bit_count() for i in a))
    stages = []
    for hubs in combinations(range(B), d):
        for inks in product(range(1 << K), repeat=d):
            for j in range(K):
                if len({(a >> j) & 1 for a in inks}) == 1:
                    if not (inks[0] >> j) & 1:
                        stages.append((j, tuple(zip(hubs, inks)),
                                       tuple(zip(hubs, (a ^ (1 << j) for a in inks)))))
                    break
    rows = []
    for i, (_, a, b) in enumerate(sorted(stages, reverse=True)):
        rows.append((tuple((-1-i, j) for j in range(d)), (0,)*d, 1))
        for z in masks:
            rows.extend(((a, z, 1 << h), (b, z, 1 << h)))
    assert len(rows) == len(set(rows))
    # Expand every test point on every active tensor using integer character sums.
    def response(active, x):
        groups, mask, _ = active
        value = 1
        for g, u in zip(groups, mask):
            value *= sum(walsh(u, t) for t in x.get(g, ()))
            if value == 0:
                break
        return value
    coeff = [Fraction(1)]
    lower = Fraction(1)
    checks = 0
    for j in range(1, len(rows)):
        curr, mask, r = rows[j]
        prev, old, m = rows[j-1]
        assert not set(prev).intersection(curr)
        x = {g: [v for v in range(r) if v & a == a] for g, a in zip(curr, mask)}
        choices = []
        for signs in product((-1, 1), repeat=d):
            x.update({g: [v for v in range(m) if walsh(a, v) == s]
                      for g, a, s in zip(prev, old, signs)})
            y = [response(row, x) for row in rows]
            assert all(v == 0 for v in y[j+1:])
            assert abs(y[j]) == r**d >> sum(a.bit_count() for a in mask)
            b = -sum(u*v for u, v in zip(y, coeff))/y[j]
            choices.append(b)
            checks += 1
        coeff.append(max(choices, key=abs))
        lower *= Fraction(m**d, 2**d*abs(y[j]))
        assert abs(coeff[-1]) >= lower
    assert abs(coeff[-1])*Fraction(rows[-1][2], 2)**d >= Fraction(2)**(
        len(stages) * d * ((1 << h)**d * (h-2)-1))
    print(d, B, K, h, len(stages), len(rows), checks, 'OK')

print('d B K h pairs active_modes tests status')
for case in [(1,2,2,4),(2,2,1,3),(2,2,2,2),(2,3,1,2),(3,3,2,1)]:
    run(*case)
