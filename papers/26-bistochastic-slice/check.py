"""Independent spot checks. All theorems are proved separately in Lean."""
from itertools import permutations
from fractions import Fraction
from itertools import combinations
import numpy as np
def terms():
    I=np.eye(6,dtype=int)
    P=I[[0,1,2,4,5,3]].copy()
    P[5]=0
    for a,b in combinations(range(3),2):
        S=I[[a,b,a+3,b+3]]
        yield P@S.T,S
    yield I[1:5].T,I[[1,2,4,5]]
def tensors():
    J=np.kron([[0,-1],[1,0]],np.eye(2,dtype=int))
    e=np.einsum
    for P,S in terms():
        yield (e('ab,ij->abij',S.T@S,P@P.T)
               -e('ia,jb->abij',P@S,P@S)-e('ib,ja->abij',P@J@S,P@J@S))
    K=np.zeros((6,6),int)
    L=K.copy()
    K[5,0],K[1,2],K[2,1],K[3,5],K[4,4]=1,1,-1,-1,1
    L[5,3],L[1,5],L[2,4],L[3,2],L[4,1]=1,1,-1,1,-1
    yield e('ia,jb->abij',K,K)
    yield e('ib,ja->abij',L,L)

def determinant(M):
    # Fraction-free elimination in unbounded Python integers
    A = M.tolist()
    n = len(A)
    sign = prev = 1
    for i in range(n-1):
        if not A[i][i]:
            r = next((j for j in range(i+1,n) if A[j][i]),None)
            if r is None:
                return 0
            A[i],A[r] = A[r],A[i]
            sign *= -1
        pivot = A[i][i]
        for j in range(i+1,n):
            for k in range(i+1,n):
                val = A[j][k]*pivot-A[i][k]*A[j][i]
                A[j][k],rem = divmod(val,prev)
                assert not rem
        prev = pivot
    return sign*A[-1][-1]


def contraction(T):
    z=0
    for p in permutations(range(6)):
        flips=sum(p[i]>p[j] for j in range(6) for i in range(j))
        terms=T[range(6),p]
        for mask in range(64):
            S=[i for i in range(6) if mask>>i & 1]
            z+=(-1)**(flips+6-len(S))*determinant(terms[S].sum(axis=0))
    return z

def balances():
    for k,T in enumerate(tensors()):
        R=np.einsum('aaij->ij',T)
        C=np.einsum('abii->ab',T)
        b=2 if k<4 else 1
        for M in [R,C]:
            assert (M==np.diag(M.diagonal())).all()
            assert M.max()<=b and M.min()>=0
        r=[1-Fraction(int(x),b) for x in R.diagonal()]
        c=[1-Fraction(int(x),b) for x in C.diagonal()]
        d=sum(r)
        assert d==sum(c) and d<=3
        print('Summand',k+1,'row sums',R.diagonal(),'column sums',C.diagonal(),'deficit after scaling',d)
        for m in (3,4,5,6,10,20):
            W=np.full((m+6,m+6),Fraction(0))
            W[:m,:m]=(1-d/m)/m
            for i in range(6):
                W[:m,m+i]=c[i]/m
                W[m+i,:m]=r[i]/m
            assert W.min()>=0
            assert (W.sum(axis=1)==[1]*m+r).all()
            assert (W.sum(axis=0)==[1]*m+c).all()

if __name__=='__main__':
    balances()
    z=contraction(sum(tensors()))
    assert z==-256
    print('Signed sum by inclusion-exclusion', z)
    print('Compression of convex combination',Fraction(z,10**6))
