"""Independent exhaustive local checks and a direct count on K(5,5). Python 3.10+."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
from math import prod

def signs(n):
    return list(product((1, -1),repeat=n))

def legal(a):
    return int(abs(sum(a)) <= 6-len(a))

def transform(values):
    # Unnormalized Walsh transform. Index one selects the signed term.
    y = list(values)
    step = 1
    while step < len(y):
        for i in range(len(y)):
            if i & step:
                a,b = y[i-step],y[i]
                y[i-step],y[i] = a+b,a-b
        step *= 2
    return y

def correction(a,b):
    return prod(a) if len(a)==4 and all(x != y for x,y in zip(a,b)) else 0

def local(d):
    first = second = 0
    for r in range(d+1):
        for c in signs(d-r):
            g,h = [],[]
            for x in signs(r):
                a,b = c+x,c+tuple(-y for y in x)
                g.append(4*legal(a)*legal(b))
                h.append(g[-1]+correction(a,b))
            for j,(a,b) in enumerate(zip(transform(g),transform(h))):
                k = j.bit_count()
                if k%2:
                    assert a==b==0
                else:
                    assert abs(a)==b*(-1)**(k//2)
                first+=1
    data=[]
    for a,b in product(signs(d),repeat=2):
        data.append(4*legal(a)*legal(b)+correction(a,b))
    const=F((64,64,64,64,50,25)[d],64)
    spin={0:F(4,5),-1:F(1,10),1:F(1,10)}
    joint={(x,y):spin[x]*spin[y]*(1+(F(1,2)*x*y if d==4 else 0)) for x,y in product(spin,repeat=2)}
    assert sum(joint.values())==1 and min(joint.values())>=0
    for j,u in enumerate(transform(data)):
        k,l=(j>>d).bit_count(),(j%(1<<d)).bit_count()
        m=sum(z*x**k*y**l for (x,y),z in joint.items())
        assert abs(F(u,4*4**d)) <= const*m
        second+=1
    moment=F()
    for xx in product(spin,repeat=d):
        for s,ps in spin.items():
            f=sum(joint[s,y]*prod(1+y*x for x in xx) for y in spin)/ps
            moment+=ps*prod(spin[x] for x in xx)*f**5
    z=(2**d*const)**5*moment
    assert z<384080 if d<5 else z==384080
    print(d, first, second, moment, z)

def matrices():
    rows = [x for x in product((0,1),repeat=5) if 2<=sum(x)<=3]
    state=Counter({(0,)*5:1})
    for i in range(5):
        t=Counter()
        for cols,mult in state.items():
            for row in rows:
                new=tuple(x+y for x,y in zip(cols,row))
                if max(new)<=3 and min(new)+4-i>=2:
                    t[new]+=mult
        state=t
    assert sum(state.values())==384080
    print("Direct matrix count",sum(state.values()))

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Enable assertions')
    print('degree first-coefficients second-coefficients fifth-moment scaled')
    for d in range(6): local(d)
    matrices()
