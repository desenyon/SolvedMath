"""Small exact checks using integer coordinates in the Gaussian integers."""
from fractions import Fraction as F
from itertools import permutations, product
from math import prod
from random import Random

def multiply(a,b):
    x,y=a
    u,v=b
    return x*u-y*v,x*v+y*u

def dot(x,y):
    s=t=0
    for (a,b),(c,d) in zip(x,y):
        s+=a*c+b*d
        t+=a*d-b*c
    return s,t

def normalized_permanent(vectors):
    A=[[dot(x,y) for x in vectors] for y in vectors]
    n=len(A)
    D=prod(A[i][i][0] for i in range(n))
    s=t=0
    for p in permutations(range(n)):
        z=1,0
        for i,j in enumerate(p):
            z=multiply(z,A[i][j])
        s+=z[0]
        t+=z[1]
    assert t==0 and s>=D>0,(t,s,D,vectors)
    return F(s,D)

def check_merges():
    rand=Random(37)
    tests=0
    for k,phase in product([15,22,97,10**9],[(0,1),(3,4),(-1,0)]):
        x=((1,0),(0,0),(0,0))
        y=(multiply((k*k-1,0),phase),multiply((0,2*k),phase),(0,0))
        z=((k,0),(0,1),(0,0))
        rho=F(k*k-1,k*k+1)
        assert rho>=F(99,100)
        for n in range(5):
            for _ in range(4):
                w=[tuple((rand.randrange(-2,3),rand.randrange(-2,3)) for _ in x)
                   for _ in range(n)]
                w=[u if dot(u,u)[0] else x for u in w]
                left=normalized_permanent([x,y]+w)
                right=(1+rho*rho)*normalized_permanent([z]+w)
                assert left>=right
                tests+=1
    print(tests,'exact phase-sensitive comparisons of the pair replacement')

def check_sharpness():
    for m in range(1,5):
        points=list(product(range(m),range(2)))
        n=len(points)
        translations=[tuple(points.index(((i+a)%m,(j+b)%2)) for i,j in points)
                      for a,b in points]
        assert all(len({p[i] for p in translations})==n for i in range(n))
        def entry(i,j):
            return int(points[i][0]==points[j][0])
        def term(p):
            return prod(entry(i,j) for i,j in enumerate(p))
        per=sum(map(term,permutations(range(n))))
        Z=sum(map(term,translations))
        rows=prod(sum(entry(i,j)**(2*10**22) for j in range(n)) for i in range(n))
        assert Z**n==per**2==rows and Z==2
        print(f'n={n}  permanent={per}  absolute sum={Z}  row product={rows}')

if __name__=='__main__':
    check_merges()
    check_sharpness()
