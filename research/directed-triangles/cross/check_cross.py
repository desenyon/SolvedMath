"""Independent exact arithmetic checks of the order-four side argument.

The general proof is in Lean. This test enumerates the directed
graphs on four labels and checks the local weights and multipliers.
"""
from itertools import combinations,permutations,product
from collections import Counter
V=set(range(4))
pairs=tuple(combinations(range(4),2))

def diagrams():
    counts=Counter()
    for dirs in product((-1,0,1),repeat=6):
        E={(i,j) if d>0 else (j,i) for (i,j),d in zip(pairs,dirs) if d}
        if any((j,k) in E and (k,i) in E for i,j in E for k in V):continue
        counts['oriented']+=1
        sinks={i for i in V if all((i,j) not in E for j in V)}
        away={i for i in V-sinks if all((i,j) not in E for j in sinks)}
        if sinks and len(away)<2:continue
        counts['escape']+=1
        if all(sum((j,i) in E for j in V)<2 for i in V):continue
        counts['fork']+=1
        for u,v,w,z in permutations(range(4)):
            mandatory={(u,w),(v,w),(w,z)}
            if E==mandatory or E==mandatory|{(u,v)}:
                counts['extra' if (u,v) in E else 'plain']+=1
                break
        else:raise AssertionError(E)
    print('Four-label counts',dict(counts))
    assert counts['plain'] and counts['extra']

def local(extra):
    out=[{1,2} if extra else {2},{2},{3},set()]
    cnt=0
    for bits in product((0,1),repeat=8):
        C={i for i in V if bits[i]}
        G={i for i in V if bits[4+i]}
        if not C<=G or any(not out[i]<=G for i in C):continue
        cnt+=1
        def fee(D):return 4*bool(C or G&D)+6*bool(C and not C&D)
        assert bool(C)+bool(G)<=len(G)+(3 in G)
        if extra:
            L=2*bool(C)+3*fee({1})+fee({0,3})+2*fee({0,1,2})
            R=12*(0 in G)+21*(1 in G)+12*(2 in G)+54*(3 in G)+18*(3 in C)
            assert L<=R
    print('Extra edge',extra,'legal patterns in the eight-bit test',cnt)
    # Substitute the four level identities in the two aggregate inequalities.
    # Variables are the common gain, the upper loss and four vertex weights.
    residual=[]
    for j in range(6):
        a,s,u,v,w,z=[int(i==j) for i in range(6)]
        r=s+4*a
        A=s-v+2*w-z+3*extra*v
        B=s-u+2*w-z
        K=s-u-v+2*z
        D=s-u-v-w
        # A,B,K,D are three times the missed masses.
        if extra:
            # First-step cost plus six times the corrected joint cost.
            # Add six copies of the sink inequality to cancel the
            # weight of sources sending directly to the sink.
            diff=(r+6*(4*r+s)+6*r)-(4*A+7*B+4*K+22*D+18*(u+v))
        else:
            # Multiply source, reach, sink bounds by 6, 3, 8 respectively.
            # Double counting uses at most two copies of the sink mass.
            diff=6*r+3*(4*r+s)+8*r-(4*A+4*B+4*K+16*D+24*(u+v))
        residual.append(diff)
    assert residual==([124,0,15,0,0,3] if extra else [104,1,0,0,0,0])
    print('Positive remainder coefficients',residual)

def growth():
    # Check iteration before any saturation, and the need for the stopping condition.
    trials=0
    for r in range(1,21):
        for T in range(r+1,60):
            d=0
            for t in range(1,20):
                d=min(T,(r+3*d+1)//2)
                if d==T:break
                assert (3**t-2**t)*r<=2**t*d
                trials+=1
    assert (3**5-2**5)*2>2**5*4
    print('Unsaturated integer recurrence checks',trials)

if __name__=='__main__':
    assert __debug__
    diagrams()
    local(False)
    local(True)
    growth()
