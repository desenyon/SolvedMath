"""Optional deterministic reconstruction with CaDiCaL 2.1.2.

The bundled trace suffices to build all Lean proofs without running
the solver. This tool uses a temporary directory and leaves the saved
inputs untouched. RUP references are kept only if needed at the root.
"""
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

    def graph(self):
        """Local constraints, with auxiliary variables for paths."""
        R = range(9)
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
        R = range(9)
        for k in (2, 1):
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
        if k == 'fix':
            return ['fix', dict(zip([(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (4, 0), (5, 1), (2, 6), (6, 5)], range(9)))[a]]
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
            j, = set(range(9)) - {v[1 if rev else 2] for v in vs}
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

def regenerate():
    assert __debug__
    g = Graph()
    g.graph()
    g.fix([(0, 1), (0, 2), (1, 2), (1, 3), (3, 4), (4, 0), (5, 1), (2, 6), (6, 5)])
    g.test()
    with TemporaryDirectory() as tmp:
        tmp = Path(tmp)
        src, prf, dest = (tmp / n for n in ('graph.cnf', 'proof.lrat', 'trace.txt'))
        with src.open('w') as f:
            print('p cnf', len(g.vars), len(g.cs), file=f)
            for c in g.cs:
                print(*c, 0, file=f)
        command = ['cadical', '--lrat', '--no-binary', '-q', str(src), str(prf)]
        result = subprocess.run(command, capture_output=True, text=True)
        if result.returncode != 20:
            raise RuntimeError(result.stdout + result.stderr)
        encode(prf, g, dest)
        if dest.read_bytes() != Path(__file__).with_name('nine.trace').read_bytes():
            raise RuntimeError('Different trace generated. Check the bundled CaDiCaL release and platform.')
        print('Regenerated the stored trace byte for byte.')
if __name__ == '__main__':
    regenerate()
