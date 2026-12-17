"""Exact small examples of the repaired weights. No Lean input data."""
from collections import Counter
from checks import families

def score(w,y):
    return sum(v if a&y else -v for a,v in w.items())

def test(F,w,el,c):
    W=sum(w.values())
    f={i:sum(v for a,v in w.items() if a&i) for i in el}
    for x in el:
        P={a&~x for a in F}
        B={a for a in F if not a&x}
        u={a:w.get(a|x,0) for a in P}
        m={a:w.get(a,0)+u[a] for a in P}
        T={a:w[a]+2*u[a] for a in B}
        rel=[(a,b) for a in P for b in P if a|b==b]
        D=[(a,b) for a,b in rel if m[a]>m[b]]
        assert sum(u.values())==f[x] and sum(m.values())==W
        assert all(u[a]<=u[b] and (b not in B or a not in B or T[a]<=T[b]) for a,b in rel)
        if any(B):
            assert max(score(T,y) for y in el if y!=x)>=0
        for y in el:
            if x==y:continue
            c['pivot and test pairs']+=1
            cost={a:u[a] if (a in B)==(not a&y) else 0 for a in P}
            assert all(2*cost[a]+(T.get(a,0)-m[a])*(1 if a&y else -1)==u[a] for a in P)
            assert 2*sum(cost.values())+score(T,y)==2*f[y]-W+f[x]
            mustpay={b if b&y else a for a,b in D if a&y==b&y}
            savings=sum(cost[a] for a in P-mustpay)
            reduced={a:(2 if a in mustpay else 1)*cost[a] for a in P}
            assert sum(reduced.values())+savings==2*sum(cost.values())
            assert all(2*(m[a]-m[b])<=reduced[a]+reduced[b] for a,b in D)
            g={b:max(2*u[b],max(2*m[a]-reduced[a] for a in P if a|b==b)) for b in P}
            assert all(g[a]<=g[b] for a,b in rel)
            assert all(abs(g[a]-2*m[a])<=reduced[a] for a in P)
            assert all(g[a]<=2*m[a] for a in B)
            assert max(score(g,z) for z in el if z!=x)>=0
            for z in el:
                if z==x:continue
                assert score(g,z)<=2*(2*f[z]-W)+sum(reduced.values())
                if score(g,z)>=0:
                    assert 3*W+savings+score(T,y)<=f[x]+2*f[y]+4*f[z]
                c['signed comparisons']+=1
            c['with a decrease']+=bool(D)
            c['strict savings']+=savings>0
            c['strict savings with a decrease']+=bool(D) and savings>0
            c['positive test score']+=score(T,y)>0

if __name__=='__main__':
    c=Counter()
    for n in range(2,5):
        el=[1<<j for j in range(n)]
        for F in families(n):
            c['families']+=1
            for w in ({s:1 for s in F},{s:1+s.bit_count()+(s&3==3) for s in F},
                      {s:int(s&1!=0)+int(s&6==6) for s in F}):
                test(F,w,el,c)
    print('Every family on 2 to 4 active elements, three increasing weights')
    for key,val in c.items():
        print(key,val)

def marginal_example():
    # Four columns correspond to yz=00,01,10,11. Coarsened, not a family.
    N,L,H,U=(2,0,0,2),(2,0,1,1),(2,0,1,1),(0,2,0,0)
    Y,Z=2,1
    def mix(*layers):
        return {a:sum(row[a] for row in layers) for a in range(4)}
    upper=mix(H,U)
    allrows=mix(N,L,H,U)
    f=lambda w,i:sum(w[a] for a in w if a&i)
    assert sum(allrows.values())==14
    assert sum(upper.values())==f(allrows,Y)==f(allrows,Z)==6
    assert f(upper,Y)==2 and f(upper,Z)==3
    assert N[1]==L[1]==H[1]==U[2]==0
    assert H[0]==L[0]>0 and H[3]*L[3]*U[1]*H[2]*L[2]>0
    assert all(a<=b for a,b in zip(L,H))
    assert all(score(w,Y)>=0 for w in (mix(N,L),mix(H),mix(L)))
    assert score(mix(N,L,H,H),Y)==0
    assert all(score(w,Z)>=0 for w in (upper,mix(N,H,U)))
    m=mix(N,L,H,U)
    cost={a:H[a] if not a&Y else U[a] for a in m}
    g={a:m[a]+cost[a]*(1 if a&Z else -1) for a in m}
    assert sum(cost.values())==2 and score(g,Z)==0
    print('Marginal example verified with total 14, single weights 6, overlaps 2 and 3.')

if __name__=='__main__':
    marginal_example()
