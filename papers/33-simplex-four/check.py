"""Exact sample cross-checks. The all-order proofs are in lean/."""
from math import factorial as fac, comb, prod
from fractions import Fraction as Q
from itertools import permutations

def laguerre(k):
    p=[Q(1)]
    q=[Q((-1)**i*comb(k,i),4**i*fac(i)) for i in range(k+1)]
    for _ in range(4):
        r=[Q(0)]*(len(p)+k)
        for i,a in enumerate(p):
            for j,b in enumerate(q):
                r[i+j]+=a*b
        p=r
    return sum(fac(i)*b for i,b in enumerate(p))

def pair_sum(k):
    a=[comb(2*i,i)*comb(2*k-2*i,k-i)*4**(k-i) for i in range(k+1)]
    return Q(sum(c*d*comb(2*i+2*j,2*i) for i,c in enumerate(a)
                 for j,d in enumerate(a)),256**k)

def direct(k):
    s=sum(prod(3 if i%4==j%4 else -1 for i,j in enumerate(p))
          for p in permutations(range(4*k)))
    return Q(s,fac(k)**4*4**(4*k))

def conv(a,b):
    return [sum(a[i]*b[k-i] for i in range(k+1)) for k in range(len(a))]

def root(a):
    assert a[0]==1
    b=[Q(1)]
    for k in range(1,len(a)):
        b.append((a[k]-sum(b[j]*b[k-j] for j in range(1,k)))/2)
    return b

def inv(a):
    assert a[0]==1
    b=[Q(1)]
    for k in range(1,len(a)):
        b.append(-sum(a[j]*b[k-j] for j in range(1,k+1)))
    return b

# Interpolatory quadrature for the arcsine law. Coefficients
# are polynomials in each angle variable of degree at most their order.
def arcsine_weights(n):
    weights=[Q(0)]*(n+1)
    for i in range(n+1):
        p=[Q(1)]
        for j in range(n+1):
            if j!=i:
                r=[Q(0)]*(len(p)+1)
                for k,c in enumerate(p):
                    r[k]-=c*Q(j,i-j)
                    r[k+1]+=c*Q(n,i-j)
                p=r
        weights[i]=sum(c*Q(comb(2*k,k),4**k) for k,c in enumerate(p))
    return [(Q(i,n),w) for i,w in enumerate(weights)]

def transformed(n):
    w=arcsine_weights(n)
    total=[Q(0)]*(n+1)
    for v,p in w:
        d=[Q(1),-v]+[Q(0)]*(n-1)
        s=root(conv([Q(1),Q(-1)]+[Q(0)]*(n-1),d))
        for y,q in w:
            b=[(1-y/2)*c for c in s]
            b[0]+=y/2
            b[1]+=y*v/2
            for k,a in enumerate(inv(root(conv(d,b)))):
                total[k]+=a*p*q
    return total

if __name__=="__main__":
    tr=transformed(12)
    for k in range(41):
        a=pair_sum(k)
        assert laguerre(k)==a
        if k<=2:
            assert direct(k)==a
        if k<len(tr):
            assert tr[k]==a
    print('Kronecker permanent by enumeration, orders 0 through 2, passed.')
    print('Laguerre integral by exact polynomial expansion, orders 0 through 40, passed.')
    print('Two transformed angular averages by formal series, orders 0 through 12, passed.')
    print('Initial normalized permanent values')
    for k in range(6):
        print(k,pair_sum(k)*Q(4,3)**(4*k))
