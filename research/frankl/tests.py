"""Independent exact arithmetic. No optimizer, floating point, or Lean inputs."""
from itertools import product, combinations
from math import prod, comb
from grid import build, balance

def check_tensor():
    endpoints=cases=tuples=0
    for v in range(1,33):
        for a in range((v+1)//2,v+1):
            for n in range(1,10):
                for L in range(-50,51):
                    slack=v*L**2+16*n*v*L-8*n*n*v-24*n*a*(L-n)
                    assert slack==2*(v-a)*(L+2*n)**2+(2*a-v)*(L-4*n)**2>=0
                    endpoints+=1
    for w in product(range(1,5),repeat=3):
        M=sum(w)
        for d in product((-1,1),repeat=3):
            b=sum(a*j for a,j in zip(w,d))
            if b>=0:continue
            for n in range(1,6):
                e1=e2=0
                marg=[0]*n
                for u in product(range(3),repeat=n):
                    v=prod(w[i] for i in u)
                    a=1<<(v.bit_length()-1)
                    L=sum(M*d[i]-b for i in u)
                    e1+=v*L
                    e2+=v*L**2
                    for j,i in enumerate(u):marg[j]+=a*d[i]
                    tuples+=1
                assert e1==0 and e2==n*(M**2-b**2)*M**n
                assert len(set(marg))==1
                if marg[0]>=0: assert 8*n<=M**2-b**2
                cases+=1
    print(endpoints,'endpoint identities,',cases,'products,',tuples,'tuples checked')

def ideal_check():
    # Simultaneous equal mixture on an R and a U coordinate of the grid.
    # Match all negative rows to distinct positive supersets. This tests
    # every upper ideal without enumerating them.
    F,P,T,x,a,b=build(6)
    assert (len(F),len(P),len(T))==(11268,10748,520)
    assert [y for y in a+b if balance(P,y)>=0]==a
    assert [y for y in a+b if balance(T,y)>=0]==b
    for Q in (P,T,F):
        for i,j in product(a,b):
            mask=i|j
            neg={s for s in Q if not s&mask}
            pos={s for s in Q if s&mask==mask}
            f={s:s|mask for s in neg if s}
            if 0 in neg:f[0]=min(pos-set(f.values()))
            assert all(s|f[s]==f[s] and f[s] in pos for s in neg)
            assert len(set(f.values()))==len(neg)
        print(len(Q),'rows, all 72 cross pairs certified by injections')

def crossing():
    # For tests of the crossing lemma the pushed mass is arbitrary.
    # Here we use two binary coordinates and small nonnegative integers.
    count=trigger=0
    for mask in range(1,16):
        F=[i for i in range(4) if mask>>i&1]
        if any((a|b) not in F for a in F for b in F) or 3 not in F: continue
        ideals=[G for k in range(1,len(F)+1) for G in combinations(F,k)
                if all((a|b) in G for a in G for b in F)]
        for m in range(9):
            val={s:(m if s&1 else -m)+(8-m if s&2 else m-8) for s in F}
            if any(sum(val[s] for s in G)<0 for G in ideals): continue
            for weights in product(range(5),repeat=len(F)):
                u=dict(zip(F,weights))
                count+=1
                if sum(val[s]*u[s] for s in F)>=0: continue
                trigger+=1
                assert any((a|b)==b and val[a]<0<val[b] and u[a]>u[b]
                           for a,b in product(F,repeat=2))
    print(count,'weight and law tests,',trigger,'negative averages with strict crossings')

def support():
    # Numerical constants of the separate counting argument in limits.md.
    assert 2**12*4097**2048 < 2**13*4096**2048
    assert 2**13*2**32*64**24 < 64**32
    assert 2**10*3**33 < 2**30*2**33
    for t in range(1,11):
        assert comb(2048*t,t)<2**(13*t)
        assert sum(comb(33*t,j) for j in range(10*t+1)) < 2**(30*t)
    print('Three base inequalities and exact binomial checks through t = 10 passed')

if __name__=='__main__':
    check_tensor()
    ideal_check()
    crossing()
    support()
