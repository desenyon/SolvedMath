"""Independent finite tests. No result from this file is imported into Lean."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations, product
from math import lcm


def oriented(out):
    return all(i not in row and all(i not in out[j] for j in row)
               for i, row in enumerate(out))


def triangle(out):
    return any(i in out[k] for i, row in enumerate(out) for j in row for k in out[j])


def entries(out):
    return [[1 if j in row else 0 if i == j or i in out[j] else -1
             for j in range(len(out))] for i, row in enumerate(out)]


def extensions(n, fixed):
    free = [(i, j) for i, j in combinations(range(n), 2)
            if (i, j) not in fixed and (j, i) not in fixed]
    for configuration in product([-1, 0, 1], repeat=len(free)):
        out = [set() for _ in range(n)]
        for i, j in fixed:
            out[i].add(j)
        for (i, j), a in zip(free, configuration):
            if a == 1:
                out[i].add(j)
            if a == -1:
                out[j].add(i)
        if not triangle(out):
            yield out


def kernel(M):
    # Exact Gauss-Jordan reduction of the transpose. All applications
    # below have nullity zero or one. Return the primitive positive ray.
    n = len(M)
    A = [list(map(Fraction, row)) for row in zip(*M)]
    pivots = []
    for j in range(n):
        p = len(pivots)
        i = next((i for i in range(p, n) if A[i][j]), None)
        if i is None:
            continue
        A[i], A[p] = A[p], A[i]
        A[p] = [x/A[p][j] for x in A[p]]
        for k in range(n):
            if k != p and A[k][j]:
                A[k] = [x-A[k][j]*y for x, y in zip(A[k], A[p])]
        pivots.append(j)
    if len(pivots) == n:
        return n, None
    assert len(pivots) == n-1
    f, = set(range(n)) - set(pivots)
    q = [Fraction(1)]*n
    for i, j in enumerate(pivots):
        q[j] = -A[i][f]
    assert all(sum(x*y for x, y in zip(col, q)) == 0 for col in zip(*M))
    scale = lcm(*(x.denominator for x in q))
    return n-1, tuple(int(x*scale) for x in q) if min(q) > 0 else None



def squares(out):
    return all(any(i in out[m] for k in out[j] for m in out[k])
               for i, row in enumerate(out) for j in row)


def homogeneous(out, D):
    T = set(range(len(out)))
    return all(len({(v in out[u], u in out[v]) for u in D}) == 1 for v in T-D)


def prime(out):
    T = range(len(out))
    return not any(homogeneous(out, set(D)) for k in range(2, len(T)) for D in combinations(T,k))


def local(out):
    return all(i in out[j] or j in out[i] for row in out for i,j in combinations(row,2))


def seven():
    # Two short arcs of the triple 0->1->2 are in squares. Their
    # remaining vertices are 3,4 and h,5 with h = 4 or h = 6.
    V = range(7)
    irregular = [{1,2}, {2,3}, {3,6}, {4}, {0,6}, {0,1,3}, {5}]
    circ = [{(i+1)%7, (i+2)%7} for i in V]
    nested = [{1,2}, {2,3}, {6}, {2,4}, {0,2}, {0,1,3,4}, {5}]
    hist = Counter()
    tested = 0
    seen = set()
    for h in (4, 6):
        fixed = {(0,1), (0,2), (1,2), (1,3), (3,4), (4,0), (2,h), (h,5), (5,1)}
        for out in extensions(7, fixed):
            tested += 1
            if not squares(out):
                continue
            M = entries(out)
            if any(M[i][j] == -1 and not any(j in out[t] for t in out[i])
                   for i in V for j in V):
                continue
            key = tuple(map(frozenset, out))
            if key in seen:
                continue
            seen.add(key)
            matches = []
            for name, ref in [('irregular', irregular), ('circulant', circ), ('nested', nested)]:
                perm = next((p for p in permutations(V)
                            if all({p[j] for j in out[i]} == ref[p[i]] for i in V)), None)
                if perm:
                    matches.append((name, perm))
            (name, perm), = matches
            hist[name] += 1
            rank, q = kernel(M)
            if name == 'irregular':
                w = [-13,-4,-18,-13,-22,-20,-19]
                assert rank == 7 and q is None
                assert all(sum(row[j]*w[perm[j]] for j in V) == 10 for row in M)
            elif name == 'nested':
                D = {i for i in V if perm[i] in (0,1,3,4)}
                assert homogeneous(out, D) and not prime(out)
            else:
                assert rank == 6 and q == (1,)*7 and local(out) and prime(out)
    print('Triangle-free completions checked across the two fixed labelings:', tested)
    print('Distinct surviving labeled patterns:', sorted(hist.items()))
    assert hist == {'irregular':4, 'circulant':1, 'nested':2}
    assert not triangle(circ) and squares(circ) and min(map(len,circ))*3 < 7

def witnesses():
    # Arbitrarily numbered examples from a search, with independent
    # integer certificates. Do not infer exhaustiveness for any order.
    examples = [
        ([[1, 2], [2, 3], [3, 6], [4], [0, 6], [0, 1, 3], [5]], [1, 1, 2, 1, 3, 2, 3]),
        ([[1, 2], [2, 3, 7], [3, 6], [4, 6], [0, 6], [0, 1, 7], [5], [2, 3, 4]], [3, 1, 3, 1, 2, 4, 4, 1]),
        ([[1, 2], [2, 3, 8], [3, 6, 8], [4, 6], [0, 5, 6], [0, 1, 7], [5, 7], [0, 1, 8], [3, 4]], [4, 0, 5, 0, 9, 3, 3, 6, 6]),
        ([[1, 2, 7], [2, 3], [6, 8], [4, 9], [0, 9], [0, 1, 8], [5, 8], [1, 3, 9], [3, 4, 7], [2, 5, 6]], [2, 1, 2, 1, 2, 0, 1, 0, 1, 1]),

    ]
    for graph, w in examples:
        out = list(map(set, graph))
        n = len(out)
        inc = [{j for j in range(n) if i in out[j]} for i in range(n)]
        assert oriented(out) and not triangle(out)
        assert prime(out) and not local(out) and not local(inc)
        assert squares(out) and all(inc) and 1 in out[0] and 2 in out[0] & out[1]
        A = entries(out)
        assert all(A[i][j] != -1 or out[i] & inc[j] for i in range(n) for j in range(n))
        # If q is strictly positive and q^T A is nonnegative, q^T A w
        # cannot be strictly negative. These w rule out such a q.
        assert min(w) >= 0 and all(sum(x*y for x,y in zip(row,w)) < 0 for row in A)
    print('Prime nonlocal patterns excluded by integer tests at orders:', [len(x) for x,_ in examples])


def enumerate_small():
    counts = Counter()
    for n in range(1,6):
        T = set(range(n))
        subsets = [set(D) for k in range(1,n) for D in combinations(T,k)]
        pairs = list(combinations(T,2))
        for choice in product([-1,0,1], repeat=len(pairs)):
            out = [set() for _ in T]
            for (i,j),t in zip(pairs,choice):
                if t==1:
                    out[i].add(j)
                elif t==-1:
                    out[j].add(i)
            counts['orientations'] += 1
            assert oriented(out)
            d = min(map(len,out))
            if 3*d<n:
                continue
            counts['dense'] += 1
            assert triangle(out)
            # Deleting sets requires losses in some surviving row.
            smaller = [D for D in subsets if 3*min(len(out[i]&D) for i in D)>=len(D)]
            if smaller:
                counts['with smaller'] += 1
                continue
            counts['minimal'] += 1
            for D in subsets:
                assert any(3*len(out[i]&D)<len(D) for i in D)
            assert 3*d<=n+1
            if n<3*d:
                assert all(any({i,j} <= row for row in out) for i,j in pairs)
    print('All orientations through order five:', sorted(counts.items()))


def boundary():
    count = 0
    for d in range(5,26):
        for loss in (0,1):
            n = 3*d-loss
            for x in (0,1):
                out = [{(i+j)%n for j in range(1,d+1)} for i in range(n)]
                for k in range(1,2+loss+x):
                    v = n-k
                    out[v].remove(0)
                    target = (v+d+1)%n
                    assert target not in out[v] and v not in out[target]
                    out[v].add(target)
                assert oriented(out) and set(map(len,out))=={d} and triangle(out)
                ins = [sum(i in row for row in out) for i in range(n)]
                assert min(ins)==ins[0]==n-2*d-1-x
                assert (2*d+ins[0]+2<=n)==bool(x)
                assert sum(2*d+y+1==n for y in ins)==1-x
                count += 1
    print('Tests on either side of the indegree cutoff, orders 3d and 3d-1:',count)


def dense_quotients():
    # Unequal substitutions into cycle powers. Rows have positive
    # weights giving every nonempty group the same total.
    count = 0
    for k in range(1,5):
        n = 3*k+1
        for phase in range(5):
            sizes = [1+3*((phase+i)%5) for i in range(n)]
            groups = []
            for i,m in enumerate(sizes):
                groups.append(list(range(sum(sizes[:i]),sum(sizes[:i+1]))))
            out = []
            weight = []
            m = lcm(*sizes)
            for i,group in enumerate(groups):
                nxt = {u for a in range(1,k+1) for u in groups[(i+a)%n]}
                b = len(group)
                for j in range(b):
                    out.append(nxt | {group[(j+a)%b] for a in range(1,(b-1)//3+1)})
                    weight.append(m//b)
            assert oriented(out) and not triangle(out) and squares(out)
            assert not local(out)
            assert all(sum(weight[j] for j in group)==m and homogeneous(out,set(group)) for group in groups)
            A = entries(out)
            for col in zip(*A):
                assert sum(w*e for w,e in zip(weight,col))==0
            assert 3*min(map(len,out))<len(out)
            count += 1
    print('Weighted triangle-free substitutions with groups of sizes 1 to 13:',count)


if __name__ == '__main__':
    enumerate_small()
    boundary()
    dense_quotients()
    seven()
    witnesses()
