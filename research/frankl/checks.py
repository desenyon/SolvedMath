"""Independent tests for the budgets and for the specified-pivot example."""
from itertools import product, combinations
from collections import Counter
from pathlib import Path
def families(n):
    def extend(F,k):
        yield F
        for x in range(k-1,-1,-1):
            if all(x|s in F or x|s==x for s in F):
                yield from extend(F|{x},x)
    yield from extend({2**n-1},2**n-1)
def project(F,x,w,res):
    P={s&~x for s in F}
    u={s:w.get(s|x,0) for s in P}
    m={s:w.get(s,0)+u[s] for s in P}
    assert sum(m.values())==sum(w.values())
    D=[(s,t) for s in P for t in P if s|t==t and m[s]>m[t]]
    for s,t in D:
        assert {s,s|x,t|x}<=F and t not in F
        assert 0<m[s]-m[t]<=w[s]<=u[s]<=u[t]
    live={s for d in D for s in d}
    e={s:u[s] if s in live else 0 for s in P} # twice the charge
    if max(P) in F:assert max(P) not in live
    lo={s:max(0,max(2*m[a]-e[a] for a in P if s|a==s)) for s in P}
    assert all(abs(lo[s]-2*m[s])<=e[s] for s in P)
    assert all(lo[a]<=lo[a|b] for a in P for b in P)
    for i in range(max(P).bit_length()):
        y=1<<i
        if y==x:continue
        diff=sum((lo[s]-2*m[s])*(1 if s&y else -1) for s in P)
        assert abs(diff)<=sum(e.values())<=sum(u.values())
        assert sum((1 if s&y else -1)*m[s] for s in P)==sum((1 if t&y else -1)*w[t] for t in F)
    if D and max(w.values())==1:
        # Exact minimum cardinality cover and maximum matching on unit drops.
        # The two sides are disjoint by the structure of the fibers.
        L=sorted({a for a,b in D})
        R=sorted({b for a,b in D})
        assert not set(L)&set(R)
        def cover(A):
            chosen={a for i,a in enumerate(L) if A>>i&1}
            return chosen|{b for a,b in D if a not in chosen}
        C=min((cover(A) for A in range(1<<len(L))),key=len)
        reachable={0}
        for a in L:
            reachable |= {S|(1<<j) for S in reachable for j,b in enumerate(R)
                          if not (S>>j&1) and (a,b) in D}
        assert len(C)==max(s.bit_count() for s in reachable)
        assert all(a in C or b in C for a,b in D)
        assert 2*len(C)<=len(live)
        res['unit cover tests']+=1
        res['strict savings over endpoint halves']+=2*len(C)<len(live)
    if D:
        # Compare against the increasing majorant from negative rows only.
        # The chosen test has integer scores scaled by the number of coordinates.
        n=(max(P)).bit_count()
        d={s:2*s.bit_count()-n for s in P}
        J=[(a,b) for a,b in D if d[a]<0<d[b]]
        Z={s for pair in J for s in pair}
        delta={s:e[s] if s in Z else 0 for s in P}
        z={b:max([0]+[2*m[a]-delta[a] for a in P if a|b==b and d[a]<0]) for b in P}
        assert all(z[a]<=z[a|b] for a in P for b in P)
        assert all((z[s]-2*m[s])*d[s]<=delta[s]*abs(d[s]) for s in P)
        res['strict cuts with drops']+=bool(J)
    res['projections']+=1
    res['with drops']+=bool(D)
    res['drops']+=len(D)
def small():
    total=Counter()
    for n in range(1,5):
        for F in families(n):
            assert all(s|t in F for s in F for t in F)
            total['families']+=1
            w1={s:1 for s in F}
            w2={s:1+s.bit_count()+(s&3==3) for s in F}
            for w in [w1,w2]:
                for j in range(n):
                    project(F,1<<j,w,total)
    print('Exhaustive through four active coordinates, two weights:',dict(total))
def obstacle():
    # Generate blocks via set differences, then check the actual Lean literals.
    R={0,7}
    H={s for s in range(64) if (s>>3)==7 or
       ((s>>3).bit_count()==2 and (s&7==7 or s&(~(s>>3))&7==0))}
    import re
    data=Path(__file__).with_name('Blocks.lean').read_text().split('def blue')[1].split('set_option')[0]
    literal=[sum(1<<int(i) for i in g.split(',')) for g in re.findall(r'\{([\d,]+)\}',data)]
    assert set(literal)==H and len(literal)==len(H)==23
    assert R.isdisjoint(H) and 63 in H
    assert all(s|t in H for s in H for t in H|R)
    assert all(s|t in R for s in R for t in R)
    def inputs(G):
        return (sum(s<<(6*i) for i,s in enumerate(q)) for q in product(G,repeat=5))
    C=set(inputs(R))
    B=C|{2**30-1}
    T=B-{0}
    assert len(B)==33 and len(T)==32
    assert all(s|t in B for s in B for t in B)
    # Enumerate all 23^5 product rows with columns packed into six lanes.
    lanes={s:sum((s>>i&1)<<(24*i) for i in range(6)) for s in H}
    packed=[0]*5
    count=0
    for a,b,c,d,e in product(lanes.values(),repeat=5):
        count+=1
        packed[0]+=a
        packed[1]+=b
        packed[2]+=c
        packed[3]+=d
        packed[4]+=e
    assert count==6436343<2**24
    n=count+len(C)
    def gap(Q,y):return sum(1 if s>>y&1 else -1 for s in Q)
    scores=[]
    for y in range(30):
        appearances=(packed[y//6]>>(24*(y%6)))%(2**24)
        scores.append((2*appearances-count+gap(C,y),gap(B,y),gap(T,y)))
    assert Counter(scores)==Counter({(-279841,1,2):15,(3637901,-31,-30):15})
    assert all(30*d+3917774*t<0 and 30*d+3917774*b<0 for d,b,t in scores)
    assert n-1+len(B)==6436407 and n-1==6436374
    print(count,'blue product rows checked, red and blue scores (P,B,T):',dict(Counter(scores)))
    print('All 30 separating inequalities hold for both tests.')
if __name__=='__main__':
    small()
    obstacle()
