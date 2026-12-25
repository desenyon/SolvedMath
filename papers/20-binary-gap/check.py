"""Independent exact tests. No part of the proof depends on this script."""
from math import comb, factorial
from random import Random
from functools import cache


@cache
def path(r):
    # Counts by matching size for a path on r vertices.
    return tuple(comb(r-i, i) for i in range(r//2+1))


@cache
def cofactor(h, j):
    # Enumerate matching sizes separately on either side of the deletion.
    return sum((-1)**(a+b)*u*v*factorial(h-a-b)
               for a, u in enumerate(path(2*j))
               for b, v in enumerate(path(2*(h-j))))


def permanent(rows):
    # Direct expansion using subsets of the available columns.
    dp = {0: 1}
    for row in rows:
        mask = sum(bit << i for i, bit in enumerate(row))
        out = {}
        for used, count in dp.items():
            avail = mask & ~used
            while avail:
                bit = avail & -avail
                avail -= bit
                out[used | bit] = out.get(used | bit, 0) + count
        dp = out
    return sum(dp.values())


def matrix(k, h, digits):
    # Selector cofactors in row order are 1,1,2,4,... .
    assert len(digits) == h+1 and all(0 <= d <= 2**(k-1) for d in digits)
    top = [[int(i <= j) for j in range(1,k)] for i in range(k)]
    for d in digits:
        carry = int(d == 2**(k-1))
        top[0].append(carry)
        for i in range(1,k):
            top[i].append(((d-carry) >> (i-1)) & 1)
    return top + [[0]*(k-1) + [int(j not in (i,i+1)) for j in range(h+1)]
                  for i in range(h)]


def data(h):
    e = [cofactor(h,j) for j in range(h//2+1)]
    w = [b-a for a,b in zip(e,e[1:])]
    for j, a in enumerate(w):
        m = h-2*j-1
        assert a == sum((-1)**i*r*factorial(m-i) for i,r in enumerate(path(2*m-1)))
        assert a > 0 and factorial(m) <= 32*a <= 32*factorial(m)
    assert w[-1] == 1
    return e,w


def goal(h):
    return 32*(h+3)**6*factorial(h)


def verify(h):
    budget = 32*(h+1)**2
    e,w = data(h)
    T = budget*sum(e[:-1])
    assert T <= goal(h-2)
    assert factorial(h) <= 32*e[0] <= 32*factorial(h)
    for z in (T,T+1,T+e[0]-1,goal(h-2),goal(h)-1,goal(h)):
        q,rem = divmod(z-T,e[0])
        digits = [budget]*len(w)+[0]
        digits[0] += q
        for j,a in enumerate(w):
            d,rem = divmod(rem,a)
            assert d <= budget
            digits[j] -= d
            digits[j+1] += d
        assert rem == 0 and min(digits)>=0 and max(digits)<=2048*(h+3)**6
        assert z == sum(x*y for x,y in zip(digits,e))


if __name__ == "__main__":
    rng = Random(109)
    for k,h in ((1,4),(4,4),(4,6),(5,8),(3,10)):
        limit = 2**(k-1)
        for i in range(18):
            ds = [rng.randrange(limit+1) if i>1 else i*limit for j in range(h+1)]
            M = matrix(k,h,ds)
            assert permanent(M) == sum(d*cofactor(h,j) for j,d in enumerate(ds))
        print(f"Direct check at k={k}, h={h} passed for 18 matrices.")
    sizes = [*range(4,42,2),64,100,128,200]
    for h in sizes:
        verify(h)
    print(f"Interval endpoints and division checks passed for {len(sizes)} even sizes up to {sizes[-1]}.")
