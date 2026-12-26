"""Optional integer checks using the exterior algebra on eight generators."""
from itertools import permutations
from random import Random

I = range(4)
rng = Random(6012)
def matrix(f):
    return [[f(i,j) for j in I] for i in I]
def unit(i,j):
    return matrix(lambda k,l: int((i,j)==(k,l)))
def adj(b):
    return matrix(lambda i,j: b[j][i].conjugate())
def form(b):
    # Interleaved order dz1, dbar1, ..., dz4, dbar4. Omit the common i/2.
    return {(1<<(2*i))|(2<<(2*j)): b[i][j]*(-1 if i>j else 1)
            for i in I for j in I if b[i][j]}
def wedge(s,t):
    out = {}
    for a,x in s.items():
        for b,y in t.items():
            if a & b:
                continue
            inv = sum((b&((1<<i)-1)).bit_count() for i in range(8) if a>>i&1)
            out[a|b] = out.get(a|b,0) + (-1)**inv*x*y
    return out
def det(a):
    t = 0
    for p in permutations(I):
        v = (-1)**sum(p[i]>p[j] for i in I for j in range(i+1,4))
        for i in I:
            v *= a[i][p[i]]
        t += v
    return t
def weight(b,c,i,j):
    if i==j:
        return 0
    z = b[i][i]*b[j][j].conjugate()
    return int(c[i][i]+c[j][j]-2*z.real+sum((a*a.conjugate()).real for a in (b[i][j],b[j][i])))
def difference(s,t):
    return {k:s.get(k,0)-t.get(k,0) for k in set(s)|set(t)}
def gaussian():
    return complex(rng.randint(-2,2),rng.randint(-2,2))
for _ in range(128):
    b = matrix(lambda i,j: gaussian())
    d = matrix(lambda i,j: gaussian())
    c = matrix(lambda i,j: 256 if i==j else d[i][j]+d[j][i].conjugate())
    identity = matrix(lambda i,j: int(i==j))
    omega = difference(wedge(form(identity),form(c)),wedge(form(b),form(adj(b))))
    w = matrix(lambda i,j: weight(b,c,i,j))
    def comp(i,j):
        if i==j:
            return 0
        k,l = sorted(set(I)-{i,j})
        return w[k][l]
    h = matrix(comp)
    assert det(w)==det(h)!=0
    for i in I:
        for j in I:
            top = wedge(wedge(form(unit(i,i)),omega),form(unit(j,j)))
            assert top.get(255,0)==h[i][j]
print("Checked 2048 auxiliary diagonal pairings in the eight-generator exterior algebra.")
print("The two hollow determinants agree in 128 tests.")
