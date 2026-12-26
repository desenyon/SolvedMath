"""Independent finite checks. No part of the formal proof imports these results."""
from functools import cache
from itertools import product, permutations, combinations


def threshold(d):
    return 1 + sum(j**j for j in range(1, d + 1))


def witness(palettes, extra):
    if not palettes:
        return {()}
    k = len(palettes)
    assert all(len(row) == k for row in palettes)
    tail = [row.copy() for row in palettes[1:]]
    if tail:
        for row in tail:
            row.remove(extra if extra in row else max(row))
        spare = next(iter(set(palettes[1]) - set(tail[0])))
    else:
        spare = None
    return set(product(*palettes)) | {(extra,) + x for x in witness(tail, spare)}


def projections(S):
    return sum(len({x[:i] + x[i+1:] for x in S}) for i in range(len(next(iter(S)))))


def check_witnesses():
    for k in range(1, 7):
        p = [list(range(k*i, k*(i+1))) for i in range(k)]
        S = witness(p, k*k if k < 3 else p[-1][-1])
        assert all(len(set(x)) == k for x in S)
        assert len(S) == threshold(k)
        mass = projections(S)
        support = len(set().union(*S))
        assert mass < len(S)
        assert support == k*k + int(k < 3)
        print(f"k={k}  tuples={len(S)}  lines={mass}  colors={support}  cost={len(S)+support}")


def check_two():
    for q in range(2, 6):
        words = list(permutations(range(q), 2))
        for n in range(1, min(10-q, len(words)) + 1):
            for P in combinations(words, n):
                assert projections(P) >= n
    print("No two-coordinate obstruction with cost below 11 (support at most five, larger supports need at least six tuples).")


@cache
def gain(k, n):
    if n == 0:
        return 0
    if k == 1:
        return n-1
    lengths = [1]*k
    while True:
        lengths[0] += 1
        from math import prod
        if prod(lengths) > n:
            lengths[0] -= 1
            break
        lengths.sort()
    volume = prod(lengths)
    return volume - sum(volume//x for x in lengths) + gain(k-1, n-volume)


def check_cuts():
    for k in range(3, 8):
        d = k - 1
        b, F = threshold(d), k**(k-2)
        fail = []
        count = 0
        for e in range(d*d):
            n = threshold(k)+e
            for m in range(b, n//(k+1)+1):
                if gain(d, m)+gain(k, n-m) <= 0:
                    continue
                count += 1
                if n-m+F <= k**k or any(
                    gain(d, m) + gain(d, y) + gain(k, n-m-y) > 0
                    for y in range((m+1)//2, (n-m)//(k+1)+1)):
                    fail.append((e, m))
        assert all(k == 4 and e >= 5 and m >= 54 for e, m in fail)
        print(f"k={k}  first cut candidates={count}  requiring separate argument={len(fail)}")
    assert all(3*gain(3, t) <= 2*t-80 for t in range(54, 82))


if __name__ == "__main__":
    check_witnesses()
    check_two()
    check_cuts()
