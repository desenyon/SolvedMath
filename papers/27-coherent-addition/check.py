"""Supplementary exact checks using Python 3 and the standard library.
All proofs in Lean are independent of this file.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import permutations, product
from math import prod, factorial

@lru_cache(None)
def signed(n):
    return [(p, (-1)**sum(p[i] > p[j] for j in range(n) for i in range(j)))
            for p in permutations(range(n))]

def contraction(H, n=4):
    # For each pair of permutations compute a determinant by Leibniz expansion.
    ans = 0
    for p, e in signed(n):
        for q, f in signed(n):
            rows = [[H(a,p[a],q[a],j) for j in range(n)] for a in range(n)]
            if not all(map(any,rows)):
                continue
            ans += e*f*sum(g*prod(rows[a][r[a]] for a in range(n))
                          for r,g in signed(n))
    return ans

def J(i,a):
    return ((a+2)%4 == i)*(1 if i>=2 else -1)

def hall(a,b,i,j):
    return (a==b and i==j) - (a==i and b==j) - J(i,b)*J(j,a)

def flipped(a,b,i,j):
    return (-1)**(i+j)*J(i,b)*J(j,a)

def A(*args):
    return hall(*args)+flipped(*args)

def G(*args):
    return 8*hall(*args)+20*flipped(*args)

def raw(m,s,z):
    def data(a,b,i,j):
        D = (i==a and j==b and (a>=4 or a%2==0) and (b>=4 or b%2==0))
        if max(a,b,i,j) >= 4:
            return z*D
        return A(a,b,i,j)+s*int(a==b==i==j and a%2==1)+z*D
    return data

def prediction(m,s,z):
    return factorial(m)*z**m*(184+2*s*s+(m+1)*z*(-40+12*s-2*s*s)
                             +(m+1)*(m+2)*z*z*(2+s*s))

def run():
    assert contraction(A)==184
    for a,b,i,j in product(range(4),repeat=4):
        def minor(*args):
            return A(*(t+(t>=u) for t,u in zip(args,(a,b,i,j))))
        assert (-1)**(a+b+i+j)*contraction(minor,3)==G(a,b,i,j)
    print('Signed three-dimensional minors matched in all 256 positions.')
    samples = [-3,-1,0,2,5]
    for s,z in product(samples,repeat=2):
        assert contraction(raw(0,s,z))==prediction(0,s,z)
    print('Independent 5 by 5 grid matched by direct signed contractions.')
    for z in [-2,1,3]:
        assert contraction(raw(1,0,z),5)==prediction(1,0,z)
    print('Direct five-dimensional contractions matched at -2, 1 and 3.')
    p,q,r = [contraction(raw(0,0,x)) for x in (0,1,-1)]
    linear,quadratic = F(q-r,2),F(q+r,2)-p
    assert (p,linear,quadratic)==(184,-40,4)
    print('Noncentral value with normalized core:',(p+10*linear+50*quadratic)/81)
    for m in range(12,10001):
        s = F(10,m+1)
        f = 184-40*(m+1)*s+2*(m+1)*(m+2)*s*s
        assert f==-16+F(200,m+1) and f<=-F(1,2)
    print('Checked the exact numerator for dimensions 16 through 10004.')

if __name__ == '__main__':
    run()
