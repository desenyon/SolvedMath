"""Independent exact finite diagnostics for the weighted reduction.

Run with Python from the project root. None of this program enters Lean.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import lcm
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from checks import entries, extensions, oriented, squares, triangle


def transpose(O):
    return [{x for x, row in enumerate(O) if y in row} for y in range(len(O))]


def matrix(O):
    return [[0 if x == y else 2 if y in row else -1
             for y in range(len(O))] for x, row in enumerate(O)]


def vec(A, p):
    return [sum(a*b for a, b in zip(row, p)) for row in A]


def add(C):
    return [sum(r) for r in C]


def invert(A):
    n = len(A)
    V = range(n)
    R = [list(map(Fraction,row))+[Fraction(i==j) for j in V] for i,row in enumerate(A)]
    for i in V:
        j = next((k for k in range(i,n) if R[k][i]),None)
        if j is None:
            return
        R[i], R[j] = R[j], R[i]
        R[i] = [v/R[i][i] for v in R[i]]
        for k in V:
            if k != i and R[k][i]:
                R[k] = [a-R[k][i]*b for a, b in zip(R[k],R[i])]
    return [r[n:] for r in R]


def copies(O, p):
    cells = [[(x,t) for t in range(3*k)] for x,k in enumerate(p)]
    ids = {v:i for i,v in enumerate(z for row in cells for z in row)}
    G = []
    for x,t in ids:
        H = {ids[v] for y in O[x] for v in cells[y]}
        H.update(ids[x,(t+j)%(3*p[x])] for j in range(1,p[x]))
        assert len(H)==3*sum(p[y] for y in O[x])+p[x]-1
        G.append(H)
    assert len(G)==3*sum(p) and oriented(G)
    assert triangle(G)==triangle(O)
    assert (3*min(map(len,G))>=len(G))==(min(vec(matrix(O),p))>0)


def exhaustive():
    C=Counter()
    for n in range(1,6):
        V=range(n)
        for O in extensions(n,set()):
            C['triangle-free orientations']+=1
            I=transpose(O)
            A=matrix(O)
            H=entries(O)
            shortcut=any(O[x]&O[y] for x in V for y in O[x])
            for p in [tuple(1+i%3 for i in V),tuple(1+(2*i+1)%4 for i in V)]:
                m=vec(A,p)
                t=vec(matrix(I),p)
                s=vec(H,p)
                assert all(3*s[v]==2*m[v]+t[v] for v in V)
                assert min(m)<=0
                C['score identities']+=n
                if not shortcut:
                    W=sum(p)
                    o=[sum(p[y] for y in row) for row in O]
                    i=[sum(p[y] for y in row) for row in I]
                    E=sum(x*y for x,y in zip(p,o))
                    assert E==sum(x*y for x,y in zip(p,i))
                    assert 4*E<=W*W
                    for x in V:
                        if m[x]>0 and any(m[y]>0 for y in O[x]):
                            assert W+3*i[x]<7*o[x]
                            C['local degree tests']+=1
                    C['weighted Mantel checks']+=1
            if all(O):
                copies(O,tuple(1+(2*i+1)%4 for i in V))
                C['circle realizations']+=1
    for n in (3,5,7,9):
        O=[{(v+i)%n for i in range(1,1+n//2)} for v in range(n)]
        for p in [tuple(1 for _ in O), tuple((i%3)+1 for i in range(n))]:
            copies(O,p)
            C['circle realizations']+=1
    print('Enumerations',dict(sorted(C.items())))


def algebra():
    # All labeled tournaments through order five. Matrices with
    # nonnegative inverse here have triangles and exercise the
    # algebraic lemmas independently of the open graph problem.
    seen=positive=unequal=0
    for n in range(1,6):
        V=range(n)
        E=list(combinations(V,2))
        for config in product(range(2),repeat=len(E)):
            O=[set() for _ in V]
            for (x,y),state in zip(E,config):
                if state:
                    O[x].add(y)
                else:
                    O[y].add(x)
            A=matrix(O)
            P=invert(A)
            seen+=1
            if P is None or min(map(min,P))<0:
                continue
            assert triangle(O)
            positive+=1
            d=lcm(*(v.denominator for row in P for v in row))
            B=[[int(x*d) for x in row] for row in P]
            for i, col in enumerate(zip(*B)):
                assert vec(A,col)==[d*int(i==j) for j in V]
            p=add(B)
            q=add(zip(*B))
            assert min(p)>0 and min(q)>0 and sum(p)==sum(q)
            assert vec(A,p)==vec(matrix(transpose(O)),q)==[d]*n
            assert all(3*x>=d for x in p+q)
            assert sum(max(0,y-x) for x,y in zip(p,q))==sum(max(0,x-y) for x,y in zip(p,q))
            unequal+=int(p!=q)
    print('Tournaments, nonnegative inverses, unequal level vectors',seen,positive,unequal)


def unequal_example():
    # A positive inverse up to scale with unequal column and row sums.
    # This graph has triangles, so only the algebra is being checked.
    O=[{1,4},{2,4},{0},{1,2},{3}]
    assert oriented(O) and triangle(O)
    B=[[21,10,43,19,37],[10,0,10,10,10],[7,10,21,13,19],
       [19,10,37,21,43],[13,10,19,7,21]]
    A=matrix(O)
    R=matrix(transpose(O))
    for i in range(5):
        assert vec(A,[row[i] for row in B])==vec(R,B[i])==[20*int(j==i) for j in range(5)]
    p=add(B)
    q=add(zip(*B))
    assert p!=q and sum(p)==sum(q)==440
    assert vec(A,p)==vec(R,q)==[20]*5
    D=sum(max(0,y-x) for x,y in zip(p,q))
    assert D==120
    for i in range(5):
        lhs=3*(vec(entries(O),p)[i]-(20-D))
        rhs=sum(3*max(0,q[j]-p[j])-(3*int(i in O[j])+int(i==j))*(q[j]-p[j]) for j in range(5))
        assert lhs==rhs
    print('Asymmetric five-vertex algebra test with triangles',p,q,'surplus',20,'distance',D)


def residues():
    V=range(7)
    all_cases=0
    found={}
    for h in (4,6):
        E={(0,1),(0,2),(1,2),(1,3),(3,4),(4,0),(2,h),(h,5),(5,1)}
        for O in extensions(7,E):
            all_cases+=1
            if not squares(O):
                continue
            if any(i!=j and j not in O[i] and i not in O[j]
                   and not any(j in O[k] for k in O[i]) for i in V for j in V):
                continue
            A=matrix(O)
            S=next(w for choices in ((0,1),(1,4)) for w in product(choices,repeat=7)
                   if any(w) and max(vec(A,w))<=0)
            found[tuple(map(frozenset,O))]=S
    assert all_cases==447 and len(found)==7
    print('Seven-vertex completions, survivors, integer tests',all_cases,len(found),list(found.values()))


def cuts(O):
    for I in transpose(O):
        for n in range(1,len(I)+1):
            for D in combinations(I,n):
                yield tuple(1 if v in D else -1 if row.intersection(D) else 0
                            for v,row in enumerate(O))


def stronger_test():
    O=[{1},{2},{3,4,5},{0,4},{0},{0,3}]
    assert oriented(O) and not triangle(O)
    A=set(cuts(O))
    B=set(cuts(transpose(O)))
    terms=[(3,(-1,1,0,0,0,0)),(8,(0,-1,1,0,0,1)),(4,(0,-1,1,1,0,-1)),
           (14,(0,1,-1,0,0,0)),(3,(0,0,1,-1,-1,-1)),(4,(1,-1,0,0,1,0))]
    assert all(r in A|B for _,r in terms)
    total=[sum(k*r[i] for k,r in terms) for i in range(6)]
    assert total==[1]*6
    # Feasibility of the weaker system on the same graph.
    p=next(p for p in product(range(3),repeat=6)
           if any(p) and max(vec(A,p))<=0 and all(p[i]<=sum(p[j] for j in O[i]) for i in range(6)))
    print('Full two-way expansion fails by integer sum',total,'one-way plus successor bound',p)


if __name__=='__main__':
    exhaustive()
    algebra()
    unequal_example()
    residues()
    stronger_test()
