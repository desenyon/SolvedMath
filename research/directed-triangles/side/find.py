"""Discover integer linear combinations and disjunctions. Run verify.py separately."""
from survey import *
import sympy as sp, math, json
def dual(A):
    a=np.zeros(A.shape[1],dtype=int);a[0]=1
    d=linprog(np.ones(len(A)),A_ub=-A.T,b_ub=-a)
    if not d.success:return None
    ids=[i for i,x in enumerate(d.x) if x>1.e-9]
    B=sp.Matrix(A[ids,:].T.tolist())
    active=[j for j,y in enumerate(d.ineqlin.residual) if y<1.e-8]
    v=next(iter(sp.linsolve((B[active,:],sp.Matrix([int(a[j]) for j in active])))))
    den=math.lcm(*(int(x.q) for x in v))
    y=[int(x*den) for x in v]
    assert min(y)>=0 and all(x>=int(a[j])*den for j,x in enumerate(B*sp.Matrix(y)))
    return {"dual":[[i,x] for i,x in zip(ids,y) if x]}
def certificate(O):
    A,names,cells,Z=build(O)
    K=[i for i,x in enumerate(names) if x[0] in ['level','neg','joint','partial']
       or (x[0]=='block' and not O[x[1]])]
    A=A[K]
    b=np.eye(len(Z),dtype=int)
    a,s=b[:2];z=b[2:7];P=b[7:];T=sum(P);r=s+4*a
    def region(pred):return sum((row for row,(C,H) in zip(P,cells) if pred(C,H)),start=0*a)
    def mass(S):return sum((z[i] for i in S),start=0*a)
    cuts=[]
    def prepare():
        for mask in range(1,32):
            D=[i for i in range(5) if (mask>>i)&1]
            for t in sorted({1,len(D)}):
                Y=region(lambda c,h:bool(c-set(D)) or len(c)>t)
                # A retained receiver of all D has no outgoing targets.
                rec=region(lambda c,h:not c and set(D)<=h)
                cut=np.array([3*rec-T+Y]+[r-2*Y-mass(C) for C in combinations(D,t)])
                cuts.append((D,t,cut))
    def visit(A,d):
        proof=dual(A)
        if proof:return proof
        if d>=8:return None
        if not cuts:prepare()
        res=linprog(-a,A_ub=A,b_ub=np.zeros(len(A)),A_eq=[Z],b_eq=[1])
        alt=[(D,t,B) for D,t,B in cuts if np.min(B@res.x)>1e-8]
        if not alt:return None
        D,t,B=min(alt,key=lambda p:(len(p[2]),-np.min(p[2]@res.x)))
        sons=[]
        for row in B:
            part=visit(np.vstack([A,row]),d+1)
            if not part:return None
            sons.append(part)
        return {'D':D,'t':t,'cases':sons}
    return visit(A,0)
if __name__=='__main__':
    out={}
    for O in canonical(5):
        tag=label(O)
        out[tag]=certificate(O)
        if not out[tag]:print('OPEN',tag)
    print(Counter('simple' if x and 'dual' in x else 'branch' if x else 'open' for x in out.values()))
    assert all(out.values()) and len(out)==82
    with open("merge.json","w") as f:json.dump(out,f,separators=(",",":"))
