def cube(mask):
    v=mask
    while v:
        yield v
        v=(v-1)&mask
    yield v
def build(r):
    u=2*r
    R=(1<<r)-1
    U=((1<<u)-1)<<r
    a=[1<<i for i in range(r)]
    b=[1<<(i+r) for i in range(u)]
    x=1<<(r+u)
    T={U|s for s in cube(R)}
    B={R|s for s in cube(U)}
    for i,y in enumerate(b):
        T.update((U^y)|v for v in cube(R^a[i//2]))
        T.update((U^y)|(R^z) for z in [0]+a)
    for j,y in enumerate(a):
        B.update((R^y)|v for v in cube(U^b[2*j]^b[2*j+1]))
        B.update((R^y)|(U^z) for z in [0]+b)
    P=B|T|{0}
    F=P|{v|x for v in T}
    return F,P,T,x,a,b
def balance(Q,y):
    return 2*sum(bool(y&s) for s in Q)-len(Q)
