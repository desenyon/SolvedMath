"""Stress tests for the signed matrices in Lemma 4 and the orientation count.
Python 3.10+ and NumPy. Floating-point tests here are diagnostics only."""
from itertools import combinations, product
from math import comb, prod
from collections import Counter
import numpy as np

def signed(n):
    E = list(combinations(range(n), 2))
    signs = np.array(list(product((-1,0,1), repeat=len(E))),dtype=float)
    a = np.zeros((len(signs),n,n))
    i,j = zip(*E)
    a[:,i,j] = signs
    a[:,j,i] = signs
    d = abs(a).sum(2)
    keep=(d.min(1)>0)
    d,a=d[keep],a[keep]
    # The new remainder estimate uses the increasing degree order.
    order = np.argsort(d,axis=1,kind="stable")
    row = np.arange(len(a))
    a = a[row[:,None,None],order[:,:,None],order[:,None,:]]
    d = d[row[:,None],order]
    t=d+1/d
    diag=np.arange(n)
    m=-a
    m[:,diag,diag]=t
    vals = np.linalg.eigvalsh(m / np.sqrt(t[:,None,:]*t[:,:,None]))
    assert np.min(vals)>0
    cost=-np.log(vals).sum(1)
    e=((1+np.log(d))/d).sum(1)
    assert (cost>=-1e-9).all() and (cost<=2*e+1e-9).all()
    unsigned=-abs(a)
    unsigned[:,diag,diag]=t
    v=np.zeros_like(t)
    u=np.zeros_like(t)
    for k in range(n):
        u[:,k]=unsigned[:,k,k]
        col=unsigned[:,k+1:,k]
        unsigned[:,k+1:,k+1:] -= col[:,:,None]*col[:,None,:]/u[:,k,None,None]
        v[:,k]=m[:,k,k]
        col=m[:,k+1:,k]
        m[:,k+1:,k+1:] -= col[:,:,None]*col[:,None,:]/v[:,k,None,None]
    assert ((v>0)&(v<=t+1e-10)).all()
    assert np.max(abs(np.log(t/v).sum(1)-cost))<1e-8
    assert (1/(1+v)<=1/d+np.log(t/v)+1e-10).all()
    assert ((u>0)&(u<=v+1e-10)).all()
    for p in (u,v):
        loss=np.log(t/p)
        w=1+np.log(d)
        assert (np.cumsum(loss-2*w/d,axis=1)<=1e-9).all()
        assert (1/(1+p)<=1/d+loss/w+1e-10).all()
        assert ((1/(1+p)-3/d).sum(1)<=1e-9).all()
    print('Signed, no isolates, vertices',n,'matrices',len(a))
    return len(a)

def euler(n):
    # Unique extension to an even graph by adjoining the final vertex.
    edges=list(combinations(range(n-1),2))
    tested=0
    for mask in range(1<<len(edges)):
        e=[p for k,p in enumerate(edges) if mask>>k&1]
        d=[sum(i in p for p in e) for i in range(n-1)]
        e.extend((i,n-1) for i,b in enumerate(d) if b%2)
        d=[sum(i in p for p in e) for i in range(n)]
        if not min(d): continue
        target=tuple(k//2 for k in d)
        dp=Counter({(0,)*n:1})
        for pair in e:
            nxt=Counter()
            for s,b in dp.items():
                for i in pair:
                    if s[i]<target[i]:
                        nxt[s[:i]+(s[i]+1,)+s[i+1:]]+=b
            dp=nxt
        assert dp[target]*(1<<len(e)) >= prod(comb(x,x//2) for x in d)
        tested+=1
    print('Even graphs, no isolates, vertices',n,'exact counts',tested)
    return tested

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Enable assertions")
    print('Signed matrix tests passed',sum(signed(n) for n in range(2,6)))
    print("Sorted prefixes, signed pivot domination and weighted remainders passed")
    print('Exact orientation tests passed',sum(euler(n) for n in range(3,7)))
