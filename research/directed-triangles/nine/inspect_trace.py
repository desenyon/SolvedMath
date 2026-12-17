"""Cross-check the saved clauses and reference indices using signed integers.

The main proof is kernel checked. This independent parser uses neither
the SAT solver nor the Lean term generator. Run with Python assertions on.
"""
from pathlib import Path
from hashlib import sha256

V = range(9)
ANCHOR = [(0,1),(0,2),(1,2),(1,3),(3,4),(4,0),(5,1),(2,6),(6,5)]
atoms = {}
clauses = [None]
deps = [None]

def E(i,j):
    return atoms['E',i,j]

def T(i,j):
    return atoms['T',i,j]

def W(d,i,j):
    return E(j,i) if d else E(i,j)

def parse_base(tag,ns):
    if tag == 'fix':
        return [E(*ANCHOR[ns[0]])]
    if tag == 'hit':
        d,k,*S = ns
        assert len(S)==3*k+1 and S==sorted(set(S)) and set(S)<=set(V)
        return [atoms['H',d,k,i,*S] for i in V]
    if tag == 'cost':
        d,k,i,*rest = ns
        exc,S = rest[:k],rest[k:]
        return [-atoms['H',d,k,i,*S]]+[W(d,i,j) for j in S if j not in exc]
    if tag == 'step':
        i,k,j = ns
        return [-E(i,k),-E(k,j),T(i,j)]
    i,j = ns
    if tag == 'fst':return [-atoms['A',i,j],i]
    if tag == 'snd':return [-atoms['A',i,j],j]
    if tag == 'loop':return [-E(i,i)]
    if tag == 'diag':return [-T(i,i)]
    if tag == 'asym':return [-E(i,j),-E(j,i)]
    if tag == 'tri':return [-T(i,j),-E(j,i)]
    if tag == 'path':
        assert i!=j
        return [E(i,j),E(j,i),T(i,j)]
    if tag == 'square':
        return [-E(j,i)]+[atoms['A',E(i,k),T(k,j)] for k in V]
    if tag == 'two':
        return [-T(i,j)]+[atoms['A',E(i,k),E(k,j)] for k in V]
    if tag in ('dn','up'):
        return [W(tag=='up',i,k) for k in V if k!=j]
    raise ValueError(tag)

def literal(n):
    assert 2 <= n < 2*len(atoms)+2
    return -(n//2) if n%2 else n//2

def main():
    assert __debug__
    raw = Path(__file__).with_name('nine.trace').read_bytes()
    names,rows = raw.decode().strip().split('\n#\n')
    for name in names.splitlines():
        kind,*fields = name.split()
        ns = list(map(int,fields))
        if kind in ('E','T'):
            assert len(ns)==2 and set(ns)<=set(V)
        elif kind=='A':
            assert len(ns)==2 and all(1<=n<=len(atoms) for n in ns)
        elif kind=='H':
            d,k,i,*s=ns
            assert d in (0,1) and k in (1,2) and i in V
            assert len(s)==3*k+1 and s==sorted(set(s)) and set(s)<=set(V)
        else:
            raise ValueError(name)
        key=(kind,*ns)
        assert key not in atoms
        atoms[key]=len(atoms)+1
    count=steps=0
    for line in rows.splitlines():
        first,*uses=line.split('|')
        tag,*terms=first.split()
        ns=list(map(int,terms))
        used=set()
        if tag!='R':
            assert not uses
            cl=parse_base(tag,ns)
        else:
            count+=1
            cl=[literal(n) for n in ns]
            slots=[None]+[-v for v in cl]
            assert uses
            for t,application in enumerate(uses):
                steps+=1
                code,idx,*args=map(int,application.split())
                assert 0<idx<len(clauses)
                used.add(idx)
                prior=clauses[idx]
                assert len(args)==len(prior)
                assert (code==0)==(t==len(uses)-1)
                assert args.count(0)==int(code!=0)
                for pos,v in zip(args,prior):
                    assert 0<=pos<len(slots)
                    if pos:
                        assert slots[pos]==-v
                    else:
                        assert literal(code)==v
                if code:
                    slots.append(literal(code))
        clauses.append(cl)
        deps.append(used)
    assert clauses[-1]==[]
    seen=set()
    todo=[len(clauses)-1]
    while todo:
        i=todo.pop()
        if i not in seen:
            seen.add(i)
            todo.extend(deps[i])
    assert len(seen)==len(clauses)-1
    print('Trace SHA-256',sha256(raw).hexdigest())
    print('Atoms',len(atoms),'instantiated lemmas',len(seen)-count,'derived clauses',count)
    print('Applications',steps,'reachable rows',len(seen),'final clause empty')

if __name__=='__main__':
    main()
