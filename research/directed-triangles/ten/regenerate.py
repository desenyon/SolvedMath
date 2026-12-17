"""Optional trace reconstruction. Requires CaDiCaL 2.1.2.
The Lean build uses only the trace. The external solver is untrusted.
"""
import ast
from itertools import combinations as C, permutations as P
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

class Graph:

    def __init__(self):
        self.vars = {}
        self.cs = []
        self.ks = []

    def var(self, *t):
        return self.vars.setdefault(t, len(self.vars) + 1)

    def add(self, k, *args):
        self.cs.append(args)
        self.ks.append(k)

    def graph(self, pair=False):
        """Local constraints, with auxiliary variables for paths."""
        R = range(10)
        e = lambda i, j: self.var('e', i, j)
        t = lambda i, j: self.var('t', i, j)
        for i in R:
            self.add('loop', -e(i, i))
        for i, j in P(R, 2):
            self.add('asym', -e(i, j), -e(j, i))
            self.add('tri', -t(i, j), -e(j, i))
            self.add('path', e(i, j), e(j, i), t(i, j))
            for z, tag, cl in [(t(i, j), 'two', [(e(i, k), e(k, j)) for k in R]), (e(j, i), 'square', [(e(i, k), t(k, j)) for k in R])]:
                aux = []
                for k, (x, y) in enumerate(cl):
                    w = self.var('and', x, y)
                    self.add('fst', -w, x)
                    self.add('snd', -w, y)
                    aux.append(w)
                self.add(tag, -z, *aux)
            for k in R:
                if k == i or k == j:
                    continue
                self.add('step', -e(i, k), -e(k, j), t(i, j))
            for rev in (0, 1):
                if pair and i == rev:
                    continue
                self.add('deg', *(e(k, i) if rev else e(i, k) for k in R if k != j))
        for i in R:
            self.add('diag', -t(i, i))

    def test(self):
        """A row with more than k hits avoids every proposed k-set cover."""
        R = range(10)
        for k in (3, 2, 1):
            for rev in (0, 1):
                for S in C(R, 3 * k + 1):
                    hs = []
                    for i in R:
                        w = self.var('row', rev, i, S)
                        hs.append(w)
                        for T in C(S, k):
                            self.add('cost' + str(k), -w, *(self.var('e', j, i) if rev else self.var('e', i, j) for j in S if j not in T))
                    self.add('hit' + str(k), *hs)

    def fix(self, p):
        for i, j in p:
            self.add('fix', self.var('e', i, j))

def emit(g,cnf):
    with cnf.open('w') as f:
        print('p cnf',len(g.vars),len(g.cs),file=f)
        for c in g.cs:print(*c,0,file=f)

V=range(10)
def ordinary():
    g=Graph()
    g.graph()
    e=lambda i,j:g.var('e',i,j)
    g.fix([(0,i) for i in range(1,5)]+[(8,0),(9,0)])
    for i in (6,7):
        g.add('fix',-e(i,0))
        g.add('fix',-e(0,i))
    for i,j in [*C(range(1,5),2),(6,7),(8,9)]:
        if (i,j)!=(1,4):g.add('fix',-e(j,i))
    for j in (1,2,3):
        g.add('cycle',-e(4,1),e(j,j+1))
    for i in (8,9):
        g.add('sort',-e(5,0),-e(5,i))
    for i in (6,7):
        g.add('sort',e(0,5),e(5,0),-e(5,i))
    g.test()
    return g


def pair():
    g=Graph()
    g.graph(True)
    e=lambda i,j:g.var('e',i,j)
    g.fix([(0,1)]+[(1,j) for j in range(2,6)]+[(j,0) for j in range(6,10)])
    for j in range(2,10):
        g.add('fix',-e(0,j))
        g.add('fix',-e(j,1))
    for j in range(2,6):g.add('fix',-e(j,0))
    for j in range(6,10):g.add('fix',-e(1,j))
    g.fix([(6,2),(2,3),(3,4)])
    for i,j in C((7,8,9),2):g.add('fix',-e(j,i))
    g.test()
    return g

def witnesses(g,mode):
    cnt=0
    for ln in Path(__file__).with_name('weights.txt').read_text().splitlines():
        tag,no,rev,data=ln.split(' ',3)
        if tag!=mode:continue
        assert rev in ('0','1') and int(no)==cnt
        h,t=data.split(') ')
        w=ast.literal_eval(h+')')
        assert len(w)==10 and all(type(i)==int for i in w) and max(w)>0
        G=[set(map(int,x)) for x in t.split()]
        assert len(G)==10 and all(i not in G[i] for i in V)
        if rev=='1':G=[{j for j in V if i in G[j]} for i in V]
        assert all(3*sum(w[j] for j in G[i])+w[i]<=sum(w) for i in V)
        clause=[]
        for i in V:
            for j in V:
                if i==j:continue
                e=g.vars['e',j,i] if rev=='1' else g.vars['e',i,j]
                if w[j]>0 and j not in G[i]:clause.append(e)
                if w[j]<0 and j in G[i]:clause.append(-e)
        assert rev=='0' and w[0]>0
        g.certificates[len(g.cs)+1]=[*[2*abs(x)+(x<0) for x in w],*[sum(1<<i for i in t) for t in G]]
        g.add('witness',*clause)
        cnt+=1
    return cnt

def encode(src, g, dest):
    variables = {v: k for k, v in g.vars.items()}
    steps = {}
    clauses = dict(enumerate(g.cs, 1))
    for line in src.open():
        row = line.split()
        if row[1] == 'd':
            continue
        idx = int(row[0])
        split = row.index('0')
        clauses[idx] = tuple(map(int, row[1:split]))
        steps[idx] = list(map(int, row[split + 1:-1]))
    root = max(steps)
    assert clauses[root] == ()
    # Work backwards from the empty clause.
    todo = [root]
    live = set()
    inferences = {}
    while todo:
        i = todo.pop()
        if i in live:
            continue
        live.add(i)
        if i not in steps:
            continue
        cl = clauses[i]
        known = {-v: None for v in cl}
        for d in steps[i]:
            assert d > 0
            c = clauses[d]
            unknown = [v for v in c if -v not in known]
            if len(unknown) == 0:
                known[0] = d
                break
            assert len(unknown) == 1, (i, d, c, unknown)
            known.setdefault(unknown[0], d)
        needed = [0]
        used = {}
        while needed:
            u = needed.pop()
            if u in used:
                continue
            d = known[u]
            if d is None:
                continue
            used[u] = d
            todo.append(d)
            needed.extend((-v for v in clauses[d] if v != u))
        order = {d: k for k, d in enumerate(steps[i])}
        # Each slot is an assumption or the conclusion of a previous unit step.
        slots = {-v: j + 1 for j, v in enumerate(cl)}
        apps = []
        for u, d in sorted(used.items(), key=lambda pair: order[pair[1]]):
            args = [0 if v == u else slots[-v] for v in clauses[d]]
            apps.append((u, d, args))
            slots[u] = len(slots) + 1
        assert apps[-1][0] == 0
        inferences[i] = apps
    ids = {i: j + 1 for j, i in enumerate(sorted(live))}

    def lit(v):
        return abs(v) * 2 + int(v < 0)

    def atom(info):
        k, *a = info
        if k == 'row':
            rev, i, s = a
            return ['H', rev, (len(s) - 1) // 3, i, *s]
        return [dict(e='E', t='T', **{'and': 'A'})[k], *a]

    def line(*args):
        return ' '.join(map(str, args))

    def base(i):
        c = clauses[i]
        k = g.ks[i - 1]
        vs = [variables[abs(z)] for z in c]
        a = vs[0][1:]
        if k in ('fix','cycle','sort'):
            return ['anchor',g.anchors[i]]
        if k == 'witness':
            return ['bound',*g.certificates[i]]
        if k in ('loop', 'diag', 'tri', 'path', 'two', 'asym'):
            return [k, *a]
        if k == 'square':
            return ['square', a[1], a[0]]
        if k == 'step':
            return ['step', *a, vs[1][-1]]
        if k in ('fst', 'snd'):
            return [k, *a]
        if k == 'deg':
            rev = vs[0][1] != vs[1][1]
            i = vs[0][2 if rev else 1]
            j, = set(range(10)) - {v[1 if rev else 2] for v in vs}
            return ['up' if rev else 'dn', i, j]
        rev, m, s = a
        n = (len(s) - 1) // 3
        if k.startswith('hit'):
            return ['hit', rev, n, *s]
        if k.startswith('cost'):
            exc = sorted(set(s) - {v[1 if rev else 2] for v in vs[1:]})
            assert len(exc) == n
            return ['cost', rev, n, m, *exc, *s]
        raise ValueError(k)
    rows = [line(*atom(variables[v])) for v in range(1, len(variables) + 1)]
    rows += ['#']
    for i in sorted(live):
        if i not in steps:
            rows.append(line(*base(i)))
            continue
        rows.append('|'.join([line('R', *(lit(v) for v in clauses[i]))] + [line(lit(u), ids[d], *args) for u, d, args in inferences[i]]))
    dest.write_text('\n'.join(rows) + '\n')
    print(len(live), 'clauses', len(inferences), 'derived', sum(map(len, inferences.values())), 'applications', max(map(len, inferences.values())), 'maximum applications per step')


def check(g,mode,name):
    g.certificates={}
    g.anchors={i:j for j,i in enumerate(i for i,k in enumerate(g.ks,1) if k in ('fix','cycle','sort'))}
    cnt=witnesses(g,mode)
    print(name,cnt,'witnesses',len(g.cs),'input clauses')
    with TemporaryDirectory() as tmp:
        src=Path(tmp)/'case.cnf'
        prf=Path(tmp)/'proof.lrat'
        dest=Path(tmp)/'trace'
        emit(g,src)
        command=['cadical','--lrat','--no-binary','-q',str(src),str(prf)]
        r=subprocess.run(command,capture_output=True)
        assert r.returncode==20,r.stderr
        encode(prf,g,dest)
        ref=Path(__file__).with_name(name+'.trace')
        if ref.read_bytes()!=dest.read_bytes():
            raise RuntimeError('Different trace. Check the CaDiCaL version and platform.')
        print('Reconstructed',ref.name,'byte for byte.')

if __name__=='__main__':
    assert __debug__
    check(ordinary(),'s','wide')
    check(pair(),'p','thin')
