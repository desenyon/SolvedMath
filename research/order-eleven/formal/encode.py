"""Translate the external derivation to instructions for building Lean proof terms."""
from pathlib import Path
from itertools import combinations
import ast
import sys
import verify

def encode(src, g, dest):
    certificates={}
    records=iter(Path(verify.__file__).with_name('weights.txt').read_text().splitlines())
    for idx,k in enumerate(g.ks,1):
        if k!='signed':continue
        a,b=next(records).split(') ')
        w=ast.literal_eval(a+')')
        rows=ast.literal_eval(b)
        certificates[idx]=[*[2*abs(x)+(x<0) for x in w],*[sum(1<<i for i in t) for t in rows]]
    # Positions in the word restricted to the changed pairs.
    cursor={}
    for i,j in combinations(range(11),2):
        n=0
        for a,b in combinations(range(11),2):
            if {i,j}.isdisjoint({a,b}):continue
            for x,y in ((a,b),(b,a)):
                cursor[i,j,x,y]=n
                n+=1
            if (a,b)==(i,j):break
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
        if k == 'non':return ['N',*a]
        if k == 'cmp':
            i,j,x,y=a
            return ['C',i,j,cursor[i,j,x,y]+1]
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
        if k=='fix': return ['pin',a[1]]
        if k=='signed': return ['bound',*certificates[i]]
        if k=='non':
            if len(c)==1:return ['diagonal',a[0]]
            if len(c)==2:return ['miss1' if vs[1][1:]==a else 'miss2',*a]
            omit,=set(range(11))-{v[2] for v in vs}
            return ['neutrals',a[0],omit]
        if k in ('lex','eq'):
            back=int(vs[0][0]=='cmp')
            x,y=vs[back+(k=='lex')][1:]
            if k=='eq':
                i,j,_,_=vs[-1][1:]
                kind='one' if c[back]<0 else 'zero'
            else:
                # The next two clauses have the same comparison bit.
                i,j,_,_=variables[clauses[i+1][-1]][1:]
                kind='less'
            n=cursor[i,j,x,y]
            assert back==(n>0)
            return [kind,i,j,n,x,y]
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
            j, = set(range(11)) - {v[1 if rev else 2] for v in vs}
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
            rows.append(line(*base(i))+'|'+line(*(lit(v) for v in clauses[i])))
            continue
        rows.append('|'.join([line('R', *(lit(v) for v in clauses[i]))] + [line(lit(u), ids[d], *args) for u, d, args in inferences[i]]))
    dest.write_text('\n'.join(rows) + '\n')
    print(len(live), 'clauses', len(inferences), 'derived', sum(map(len, inferences.values())), 'applications', max(map(len, inferences.values())), 'maximum applications per step')



if __name__=='__main__':
    if not __debug__: raise SystemExit('Use Python with assertions enabled')
    encode(Path(sys.argv[1]),verify.instance(),Path(sys.argv[2]))
