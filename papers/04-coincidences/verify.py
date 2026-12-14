#!/usr/bin/env python3
"""Independent finite checks for Coincidences between consecutive shifts.

Usage: python3 verify.py                 (default: 100000 terms)
       python3 verify.py 5000            (smaller sample)
Requires Python 3.9+ with assertions enabled, no third-party packages.
The proofs for unbounded indices are in main.tex.
"""
from collections import Counter, deque
import sys


def complement(c, size):
    """Generate by listing the least unused positives, without jump formulas."""
    a, b, pending = [], [], deque()
    k = 1
    for n in range(size):
        while len(b) <= 4*n:
            if pending and pending[0] == k:
                pending.popleft()
            else:
                b.append(k)
            k += 1
        value = b[2*n] + b[4*n] + c
        assert value > b[-1] and (not a or value > a[-1])
        a.append(value)
        pending.append(value)
    return a


def exits(m):
    """Return the terminal index and step count in the offset-6 proof."""
    count = 0
    while m % 3:
        j, r = divmod(m, 3)
        m = j if r == 1 else 2*j+1
        count += 1
    return m, count


def gapset(difference, value):
    marks = [j for j, entry in enumerate(difference) if entry == value]
    return {b-a for a, b in zip(marks, marks[1:])}


def witnesses(difference, value, pairs):
    for a, b in pairs:
        assert difference[a] == difference[b] == value, (a, b)
        assert value not in difference[a+1:b], (a, b)


def first_departures():
    small = [2, 1, None, 1, 4, 3, 3, 2, 7, 5, 4, 3]
    selected = [*range(257), 1_001, 3_066, 19_999, 20_000, 20_001, 20_002, 20_003]
    for c in selected:
        L = small[c] if c < 12 else (c + 16 - 5*(c % 4))//4
        size = 10_001 if L is None else L+2
        a = complement(c, size)
        second = complement(c+1, size)
        first = next((i for i in range(size) if second[i]-a[i] != 1), None)
        assert first == L, (c, first, L)
        skips = {v-i-1 for i, v in enumerate(a)}
        first_hit = next((i for i in range(1,size) if 2*i in skips or 4*i in skips), None)
        assert first_hit == L
        if c == 2:
            assert all(y == x+1 == 7*i+5 for i,(x,y) in enumerate(zip(a,second)))
    print(f"First departures checked at {len(selected)} offsets, including c=20000.")


def compare_six(size):
    a,b = complement(6,size),complement(7,size)
    d = [y-x for x,y in zip(a,b)]
    for n in range(size):
        if n==0 or n%3:
            expected = 1
        else:
            s,t = exits(n//3)
            expected = 0 if s==0 else (-1)**(t+1)
        assert d[n]==expected, (n, d[n], expected)
    assert [n for n,v in enumerate(d) if v==0][:7] == [3,6,12,21,33,39,51]
    assert gapset(d,-1)=={3,6,9} and gapset(d,1)=={1,2}
    witnesses(d,-1,[(9,18),(18,24),(24,27)])
    witnesses(d,1,[(0,1),(2,4)])
    print("c=6 counts", dict(sorted(Counter(d).items())))
    print("Largest complete coincidence gap in sample:",max(gapset(d,0)))


def compare_nine(size):
    a,b = complement(9,size),complement(10,size)
    d = [y-x for x,y in zip(a,b)]
    w = [1]
    for n in range(1,size):
        m,r = divmod(n,3)
        if r==0:
            w.append(0)
        elif r==1:
            w.append(1-w[m-1] if m>0 else 1)
        else:
            w.append(1-w[2*m])
    for n in range(size):
        assert a[n]-7*n-1 == (10 if n==0 else 8+w[n])
        assert b[n]-7*n-1 == {0:11,1:10,5:8,19:10}.get(n,9)
    assert [(j,i) for j,i in enumerate(d) if i not in (0,1)]==[(5,-1),(19,2)]
    assert gapset(d,0)=={1,2,3,4,6,7} and gapset(d,1)=={1,2,3}
    witnesses(d,0,[(10,11),(8,10),(13,16),(16,20),(1130,1136),(31,38)])
    witnesses(d,1,[(0,1),(4,6),(9,12)])
    print("c=9 exceptional differences:",[(j,d[j]) for j in [5,19]])


def compare_zero(size):
    a,b = complement(0,size),complement(1,size)
    d = [y-x for x,y in zip(a,b)]
    x = [exits(n)[1] % 2 for n in range(size)]
    for n in range(size):
        assert a[n] == 7*n + 2 + (n%3!=0)
        assert b[n] == 7*n + 3 + x[n]
    assert set(d)=={0,1}
    for j in range(size//27):
        u = [0,1,1,0,x[2*j],1,0,x[4*j+1],x[j],0,1,x[4*j+2],0,
             x[2*j+1],x[2*j+1],0,x[4*j+3],x[8*j+7]]
        assert [1-d[27*j+r] for r in range(27) if r%3] == u
    assert gapset(d,0)==set(range(1,14))-{6,11} and gapset(d,1)=={1,2,3}
    witnesses(d,0,[(70,71),(2,4),(8,11),(4,8),(11,16),(103,110),(62,70),
                   (43,52),(421,431),(1313,1325),(205,218)])
    witnesses(d,1,[(0,1),(1,3),(69,72)])
    print("c=0 complete coincidence gap set:",sorted(gapset(d,0)))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O to enable assertions.")
    n = int(sys.argv[1]) if len(sys.argv)>1 else 100_000
    if n < 1326:
        raise SystemExit("Choose at least 1326 terms to include the last witness.")
    first_departures()
    print(f"Comparing {n:,} terms at each pair of offsets.")
    compare_six(n)
    compare_nine(n)
    compare_zero(n)
    print("All finite checks passed.")
