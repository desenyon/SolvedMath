"""Independent integer checks for upper sets and all-coordinate distributions."""
from collections import Counter
from functools import lru_cache
from itertools import combinations_with_replacement
from checks import families

def elements(bits):
    return tuple(1<<i for i in range(bits.bit_length()) if bits>>i&1)

def upper_sets(F):
    # Visit potential supersets first. A row may be taken exactly when
    # every one of its proper supersets has already been taken.
    rows=sorted(F,reverse=True)
    larger={a:{b for b in F if b!=a and a|b==b} for a in F}
    def visit(i,S):
        if i==len(rows):
            yield S
            return
        a=rows[i]
        yield from visit(i+1,S)
        if larger[a]<=S:
            yield from visit(i+1,S|{a})
    yield from visit(0,frozenset())

@lru_cache(None)
def half_pair(F):
    # Small-instance search only. Two atoms need not suffice in general.
    E=elements(max(F))
    candidates=list(combinations_with_replacement(E,2))
    assert E
    for S in upper_sets(F):
        f={x:sum(bool(x&a) for a in S) for x in E}
        candidates=[(a,b) for a,b in candidates if f[a]+f[b]>=len(S)]
        assert candidates
    return candidates[0]

def law(F,x):
    B=frozenset(a for a in F if not a&x)
    P=frozenset(a&~x for a in F)
    if not any(B):
        # The alternative from Common.anchor.
        return Counter((x,)+3*half_pair(F)),False
    return Counter((x,)+half_pair(B)+2*half_pair(P)),True

def dot(p,f):
    return sum(v*f[x] for x,v in p.items())

def check(F,E,c):
    c['families']+=1
    p={}
    edges={}
    for x in E:
        p[x],two=law(F,x)
        c['two smaller laws' if two else 'direct half law']+=1
        assert sum(p[x].values())==7 and p[x][x]>=1
        if two:assert p[x][x]==1
        edges[x]=[(a,a|x) for a in F if not a&x and a|x in F]
    mix=sum(p.values(),Counter())
    assert all(mix[x]>=1 for x in E) and sum(mix.values())==7*len(E)
    slack={}
    for S in upper_sets(F):
        c['upper subfamilies']+=1
        f={x:sum(1 for a in S if a&x) for x in E}
        total=0
        for x in E:
            k=sum(a not in S and b in S for a,b in edges[x])
            assert all(a not in S or b in S for a,b in edges[x])
            step=dot(p[x],f)-3*len(S)-k
            assert step>=0
            total+=k
            c['pivot inequalities']+=1
            c['crossings in pivot tests']+=k
            c['tight nonempty pivot tests']+=bool(S) and step==0
        slack[S]=dot(mix,f)-3*len(E)*len(S)-total
        assert slack[S]>=0
    for w in ({a:1+a.bit_count()+(a&3==3) for a in F},
              {a:int(a&1!=0)+int(a&6==6) for a in F}):
        c['nonuniform weight tests']+=1
        W=sum(w.values())
        f={x:sum(w[a] for a in F if a&x) for x in E}
        delta={x:sum(w[b]-w[a] for a,b in edges[x]) for x in E}
        val=dot(mix,f)-3*len(E)*W-sum(delta.values())
        assert val>=0
        # Integer layers independently give the same linear expression.
        assert val==sum(slack[frozenset(a for a in F if w[a]>=d)] for d in range(1,max(w.values())+1))
        for x in E:
            assert 3*W+delta[x]<=dot(p[x],f)
            assert 0<=delta[x]<=f[x]
        pad={a:w[a] for a in F if a and w[a]>0}
        d=min(pad.values())
        pad[0]=d
        assert all((a|b) in pad and pad[a]<=pad[a|b] for a in pad for b in pad)
        assert sum(pad.values())==W+d-w.get(0,0)>=W
        assert all(f[x]==sum(pad[a] for a in pad if a&x) for x in E)
        c['strict padding gains']+=d>w.get(0,0)

if __name__=='__main__':
    c=Counter()
    for n in range(2,5):
        E=elements((1<<n)-1)
        for F in families(n):
            check(frozenset(F),E,c)
    for k,v in c.items():print(k,v)


def eight():
    F=frozenset([12,14,20,21,28,29,30,31])
    assert all(a|b in F for a in F for b in F)
    assert all(a&4 and a.bit_count()>=2 for a in F)
    x,y,z=8,1,2
    B=frozenset(a for a in F if not a&x)
    P=frozenset(a&~x for a in F)
    for G,t in ((B,y),(P,z)):
        assert all(a|t in G for a in G)
        for S in upper_sets(G):
            assert 2*sum(1 for a in S if a&t)>=len(S)
    f={i:sum(1 for a in F if a&i) for i in (x,y,z,4)}
    assert (len(F),f[x],f[y],f[z],f[4])==(8,6,3,3,8)
    assert len(F)-2*f[z]==2 and f[y]-f[z]==0
    print('Eight-row obstruction, total and counts',len(F),f[x],f[y],f[z],f[4])

if __name__=='__main__':
    eight()
