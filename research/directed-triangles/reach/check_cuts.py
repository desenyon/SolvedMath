"""Small exact checks of the expansion estimates at and below zero gain.

The theorem in Lean uses the positive level systems of a hypothetical
minimum obstruction. Here arbitrary systems of equal total have their
common lower gain computed directly. We verify the local inequalities
on all proper nonempty subsets before checking the resulting bounds.
"""
from itertools import product

def test(name,adj,p,q):
    n=len(p)
    V=frozenset(range(n))
    f=[frozenset(row) for row in adj]
    b=[frozenset(i for i in V if j in f[i]) for j in V]
    def w(S,u):return sum(u[i] for i in S)
    W=sum(p)
    assert sum(q)==W and min(p+q)>0
    assert all(i not in f[i] and not f[i]&b[i] and all(not f[j]&b[i] for j in f[i]) for i in V)
    a=min(3*w(G[i],u)+u[i]-W for G,u in [(f,p),(b,q)] for i in V)
    assert a<=0
    D=sum(max(y-x,0) for x,y in zip(p,q))
    m=[min(x,y) for x,y in zip(p,q)]
    assert sum(m)==W-D
    for bits in range(1,2**n-1):
        S={i for i in V if bits>>i & 1}
        for G,u in [(f,p),(b,q)]:
            assert min(3*w(G[i]&S,u)+u[i] for i in S)<=w(S,u)
    count=sharp=paths=growing=0
    for tags in product(range(3),repeat=n):
        S=frozenset(i for i in V if tags[i]==0)
        T=frozenset(i for i in V if tags[i]==1)
        if not S or not T:continue
        B=V-S-T
        def d(A,u):return W+a-3*w(B,u)-w(A,u)
        def step(G,A):return A|(frozenset().union(*(G[i] for i in A))-B)
        c=2*(w(B,p)+w(B,q))-w(V-B,m)-2*a
        if step(f,S)==S:
            count+=1
            assert c>=0 and 4*(w(B,p)+w(B,q))>=(n-len(B)+4)*a
            sharp+=int(c==0)
        X,Y=frozenset({min(S)}),frozenset({max(T)})
        A,C=X,Y
        for t in range(1,n+1):
            A,C=step(f,A),step(b,C)
            if A!=V:assert 3**t*d(A,p)<=2**t*d(X,p)
            if C!=V:assert 3**t*d(C,q)<=2**t*d(Y,q)
            if A&C:break
            paths+=1
            growing+=int(A!=X or C!=Y)
            assert -(3**t)*c<=2**t*(d(X,p)+d(Y,q))
    print(name,'gain',a,'cuts',count,'equalities',sharp,'disjoint steps',paths,'with growth',growing)

def main():
    assert __debug__
    for n in (4,7):
        g=[{(i+j)%n for j in range(1,1+n//3)} for i in range(n)]
        test('cyclic '+str(n),g,[1]*n,[1]*n)
        test('unequal '+str(n),g,list(range(1,n+1)),list(range(n,0,-1)))
    rows='12345 267 367 467 167 12346 78 89 09 05'
    w=[4,1,1,1,1,4,4,4,4,4]
    test('ten vertices',[set(map(int,s)) for s in rows.split()],w,w)
if __name__=='__main__':main()
