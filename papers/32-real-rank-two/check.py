"""Supplementary checks for the real two-dimensional transposition problem.

Uses Python 3.10+ and the standard library. Run from the paper directory.
All comparisons use integers or fractions. The decimal square roots below
only propose the columns, which are then compared to the Lean sources.
"""
from decimal import Decimal, localcontext
from fractions import Fraction
from itertools import permutations
from math import factorial, prod
from pathlib import Path
from random import Random
import re

N = 40
D = 10**10
T = 6076252185
indices = range(N)


def weight(u):
    return 2**(39-u) * (factorial(39) // factorial(u))


def aux():
    # Pairs (c,b) stand for c + b L, with 1/L = 6L-2.
    values = [(0,0)]*3 + [(6,-12)]
    for k in range(3, 2*N-1):
        c,b = values[-1]
        delta = c - factorial(k)
        values.append((b - 2*delta + (k-1)*factorial(k), 6*delta))
    return values


H = aux()


def entry(near, e, u, v, t):
    if near and e == 0 and min(u,v) == 0:
        return 0
    i, k = 2*u+e, u+v+e
    h = H[k][0]*D + H[k][1]*t if near else {3:-2*D,2:-4*D//25}.get(k,0)
    b = -factorial(i)*int(i > 0) if u == v else abs(u-v)*factorial(k-1)
    y = (b*D - (-1)**e*h)*weight(u)*weight(v)
    if u == v:
        y += factorial(i+1)*t*weight(u)**2
        row = factorial(u+e)*2**(u+e+1)*weight(0)
        y -= 2*D*weight(u)*(row - sum(factorial(u+v+e)*weight(v) for v in indices))
    return y


def columns(near, e):
    with localcontext() as ctx:
        ctx.prec = 130
        b = [[Decimal(entry(near,e,i,j,T)) for j in indices] for i in indices]
        for i in indices:
            b[i][i] -= Decimal(D*factorial(2*i+e+1)*weight(i)**2)/10000
        result = []
        for p in range(int(near and not e), 3):
            diag = b[p][p].sqrt()
            col = [int(b[p][i]/diag) if i >= p else 0 for i in indices]
            result.append(col)
            b = [[b[i][j]-col[i]*col[j] for j in indices] for i in indices]
        if len(result) < 3:
            result.append([0]*N)
        return result


def certificate_checks():
    assert 6*T*T < 2*T*D+D*D and 6*(T+1)**2 > 2*(T+1)*D+D*D
    for near in (False, True):
        for e in (0,1):
            name = ('Near' if near else 'Far') + ('Odd' if e else 'Even')
            src = (Path('lean/R')/(name+'.lean')).read_text()
            stored = [list(map(int, line.split(',')))
                      for line in re.findall(r'\[([0-9,-]+)\] : List Int', src)]
            assert stored == columns(near,e)
            for t in (T,T+1):
                for i in indices:
                    row = [entry(near,e,i,j,t)-sum(c[i]*c[j] for c in stored)
                           for j in indices]
                    assert 2*row[i] >= sum(map(abs,row))
    print('Four sets of columns reproduced and 320 integer row bounds checked.')


def poly(rows):
    a = [1]
    for slope,base in rows:
        a = [base*x+slope*y for x,y in zip(a+[0],[0]+a)]
    return a


def direct(rows):
    # Classify each permutation itself, without forming any minors.
    n = len(rows)
    a = [[x*z+y*w for x,y in rows] for z,w in rows]
    per = selected = 0
    for s in permutations(range(n)):
        p = prod(a[i][s[i]] for i in range(n))
        per += p
        if s[0] and s[s[0]] == 0:
            selected += p
    return selected,per


def coefficients(rows):
    m = len(rows)
    x = poly(rows) + [0]*(m+1)
    deleted = [poly(rows[:i]+rows[i+1:]) for i in range(m)]
    per = sum(factorial(m-i)*factorial(i+1)*x[i]**2 for i in range(m+1))
    sel = 0
    for k in range(1,m+1):
        z = sum(row[0]**2*a[k-1]**2 for row,a in zip(rows,deleted))
        assert z == k*x[k]**2 - sum(2*(k-i)*x[i]*x[2*k-i] for i in range(k))
        sel += factorial(m-k)*factorial(k-1)*z
    return sel,per


def examples():
    rng = Random(607625)
    slopes = [(a,b) for a in range(-2,3) for b in range(-2,3) if a or b]
    count = 0
    for n in range(2,9):
        for rows in [[(1,0)]*(n-1),[(0,1)]*(n-1)] + [
                rng.choices(slopes,k=n-1) for _ in range(24)]:
            s,p = direct([(1,0)]+rows)
            assert (s,p) == coefficients(rows)
            assert p > 0 and 6*s*s <= 2*s*p + p*p
            count += 1
    print(count, 'permutation comparisons passed at orders 2 through 8.')
    for r in (0,1,2,8,32,128):
        # Rational slopes also give an exact check of the family formulas.
        z = Fraction(47,19)
        s,p = coefficients([(z,1),(-z,1)] + [(0,1)]*r)
        assert p == factorial(r+2)+6*factorial(r)*z**4
        assert s == 2*factorial(r+1)*z**2+2*factorial(r)*z**4
    print('Six rational two-slope examples passed through order 131.')


if __name__ == '__main__':
    certificate_checks()
    examples()
