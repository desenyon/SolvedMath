"""Verify two integer identities without any optimizer, enumeration library, or imports from the search."""
from itertools import product

def add(*terms):
    return tuple(map(sum,zip(*terms,strict=True)))
def mul(c,v):
    return tuple(c*x for x in v)
def sub(u,v):
    return add(u,mul(-1,v))

# Basis coordinates a,s,p0,p1,p2,p3,p4,T,J,B,Y,g0,g1,g2,g3,g4
a,s,p0,p1,p2,p3,p4,T,J,B,Y,g0,g1,g2,g3,g4 = [
    tuple(int(i==j) for i in range(16)) for j in range(16)]
Z=add(p0,p1,p2,p3,p4)
r=add(s,mul(4,a))
joint=add(mul(4,r),s,mul(-4,J),mul(-6,B))
partial=add(r,mul(-3,p1),mul(-2,Y))
gap=add(mul(5,T),mul(-5,Z),mul(-2,s),mul(-1,a))
def level(g,z,*out):
    return sub(add(mul(3,g),Z),add(s,z,mul(3,add(*out))))
c0=level(g0,p0,p3)
c1=level(g1,p1,p2,p4)
c2=level(g2,p2,p4)
c3=level(g3,p3,p1,p2)
c4=level(g4,p4,p0)
cyc=add(c0,c2,c3,c4)
m=add(g0,g2,g3,g4)
retained=add(r,mul(-1,p1),mul(-2,Y))
target=add(mul(2,T),mul(-3,g1),mul(-2,Y))
bill1=add(mul(15,m),mul(-12,J),mul(-18,B),mul(-10,Y))
bill2=add(mul(24,m),mul(12,g4),mul(-24,J),mul(-36,B),mul(-24,Y))
assert add(mul(3,joint),mul(5,cyc),mul(5,retained))==add(mul(68,a),bill1)
assert add(mul(7,partial),mul(6,joint),mul(8,cyc),mul(4,c4),mul(5,c1),
           mul(-2,gap),mul(5,target))==add(mul(126,a),mul(7,p0),p1,mul(4,p2),mul(19,p3),bill2)
print('Retained L rows have surplus at least 68a/5.')
print('Target 1 has surplus at least (126a+7p0+p1+4p2+19p3)/5.')
# Check all ternary assignments. 1 denotes L -> U, -1 denotes U -> L.
# H need not be nonempty for this proof.
k=0
for row in product((-1,0,1),repeat=5):
    if any(row[i]==1 and row[j]==-1 for i,j in
           [(0,3),(1,2),(1,4),(2,4),(3,1),(3,2),(4,0)]):continue
    f=1 in row
    y=any(row[i]==1 for i in (0,2,3,4))
    b=f and not y
    j=f or any(row[i]!=-1 for i in (0,2,3,4))
    weights=(0,)*8+(int(j),int(b),int(y))+tuple(int(t!=-1) for t in row)
    for bill in bill1,bill2:
        assert sum(x*y for x,y in zip(weights,bill,strict=True))>=0
    k+=1
print('Both pointwise inequalities verified for',k,'assignments.')
