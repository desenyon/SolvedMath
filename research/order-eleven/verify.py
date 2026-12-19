"""Check the 11-vertex diagnostic with Python 3 and CaDiCaL 2.1.2.
The solver supplies a list of candidate derivations. This script checks
them by reverse unit propagation. The formal directory uses a separately generated proof trace.
"""
import ast
from itertools import combinations as C, permutations as P
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")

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

    def graph(self):
        """Local constraints, with auxiliary variables for paths."""
        R = range(11)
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
                self.add('deg', *(e(k, i) if rev else e(i, k) for k in R if k != j))
        for i in R:
            self.add('diag', -t(i, i))

    def test(self):
        """A row with more than k hits avoids every proposed k-set cover."""
        R = range(11)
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

V=range(11)
def lexical():
    g=Graph()
    g.graph()
    e=lambda i,j:g.var('e',i,j)
    g.fix([(0,i) for i in range(1,5)])
    # Compare the encoding with its image under each transposition.
    # A cmp variable is true if all examined bits still agree.
    for i,j in C(V,2):
        s=lambda k: i if k==j else j if k==i else k
        prev=[]
        for a,b in C(V,2):
            if s(a)==a and s(b)==b:continue
            for k,h in [(a,b),(b,a)]:
                x=e(k,h);y=e(s(k),s(h))
                nex=g.var('cmp',i,j,k,h)
                g.add('lex',*prev,-y,x)
                g.add('eq',*prev,x,y,nex)
                g.add('eq',*prev,-x,-y,nex)
                prev=[-nex]
            if (a,b)==(i,j): break
    for i in V:
        for j in V:
            n=g.var('non',i,j)
            if j==i:g.add('non',-n)
            for x in [e(i,j),e(j,i)]:g.add('non',-n,-x)
            g.add('non',*(g.var('non',i,k) for k in V if k!=j))
    return g
def instance():
    g=lexical()
    g.test()
    for ln in Path(__file__).with_name('weights.txt').read_text().splitlines():
        w, rows=ln.split(') ')
        w=ast.literal_eval(w+')')
        rows=ast.literal_eval(rows)
        assert type(w) is tuple and type(rows) is list and all(type(row) is list for row in rows)
        assert len(w)==len(rows)==11 and all(type(x) is int for x in w) and max(w)>0
        assert all(sorted(set(row))==row and all(type(x) is int and x in V for x in row) for row in rows)
        assert all(i not in row and 3*sum(w[j] for j in row)+w[i]<=sum(w) for i,row in enumerate(rows))
        g.add('signed', *(g.vars['e',i,j]*(1 if w[j]>0 else -1)
            for i in V for j in V if i!=j and
            (w[j]>0 and j not in rows[i] or w[j]<0 and j in rows[i])))
    print(len(g.vars),'variables,',len(g.cs),'clauses,',g.ks.count('signed'),'signed witnesses',flush=True)
    return g

def check(g, proof):
    # Retain all earlier clauses. Deletions affect only solver memory.
    clauses = dict(enumerate(g.cs,1))
    count=0
    for ln in proof.open('rb'):
        tokens=ln.split()
        if tokens[1]==b'd': continue
        idx=int(tokens[0])
        assert idx>0 and idx not in clauses and tokens[-1]==b'0'
        end=tokens.index(b'0')
        target=tuple(map(int,tokens[1:end]))
        assert all(target)
        false=set(target)
        for ref in map(int,tokens[end+1:-1]):
            assert ref>0
            # Every literal but one must be false. With none left we
            # have a contradiction under the negated target clause.
            unit=0
            for v in clauses[ref]:
                if v not in false:
                    assert unit==0 or unit==v, (idx,ref,unit,v)
                    unit=v
            if unit==0:break
            false.add(-unit)
        else:
            raise ValueError(('No contradiction',idx))
        clauses[idx]=target
        count+=1
        if not target:
            print('RUP checked',count,'derived clauses through the empty clause')
            return
    raise ValueError('Missing empty clause')

def solve(g, folder):
    cnf = folder / 'problem.cnf'
    proof = folder / 'proof.lrat'
    emit(g, cnf)
    result = subprocess.run(['cadical', '--lrat', '--no-binary', '-q', str(cnf), str(proof)])
    assert result.returncode == 20
    return proof

if __name__ == '__main__':
    import sys
    g = instance()
    if len(sys.argv) > 1:
        check(g, Path(sys.argv[1]))
    else:
        with TemporaryDirectory() as tmp:
            check(g, solve(g, Path(tmp)))
