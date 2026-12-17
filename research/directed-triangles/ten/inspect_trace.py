"""Cross-check the saved clauses and reference indices using signed integers.

The main proof is kernel checked. This independent parser uses neither
the SAT solver nor the Lean term generator. Run with Python assertions on.
"""
from pathlib import Path
from hashlib import sha256

V = range(10)
wide = [
    [1],[2],[3],[4],[80],[90],[-60],[-6],[-70],[-7],
    [-21],[-31],[-32],[-42],[-43],[-76],[-98],
    [-41,12],[-41,23],[-41,34],[-50,-58],[-50,-59],[5,50,-56],[5,50,-57]]
thin = [
    [1],[12],[13],[14],[15],[60],[70],[80],[90],
    [-2],[-21],[-3],[-31],[-4],[-41],[-5],[-51],
    [-6],[-61],[-7],[-71],[-8],[-81],[-9],[-91],
    [-20],[-30],[-40],[-50],[-16],[-17],[-18],[-19],
    [62],[23],[34],[-87],[-97],[-98]]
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
    if tag == 'anchor':
        idx,=ns
        return [(1 if a>0 else -1)*E(*divmod(abs(a),10)) for a in ANCHOR[idx]]
    if tag == 'bound':
        assert len(ns)==20 and min(ns)>=0
        w=[(-1 if z%2 else 1)*(z//2) for z in ns[:10]]
        assert w[0]>0
        output=[]
        for i,mask in enumerate(ns[10:]):
            assert mask<1024 and not (mask>>i & 1)
            targets={j for j in V if mask>>j & 1}
            assert 3*sum(w[t] for t in targets)+w[i]<=sum(w)
            for j in V:
                if i==j:continue
                if j not in targets and w[j]>0:output.append(E(i,j))
                if j in targets and w[j]<0:output.append(-E(i,j))
        return output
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
        if ANCHOR is thin:assert i!=int(tag=='up')
        return [W(tag=='up',i,k) for k in V if k!=j]
    raise ValueError(tag)

def literal(n):
    assert 2 <= n < 2*len(atoms)+2
    return -(n//2) if n%2 else n//2

def main(name,pins):
    global ANCHOR
    print(name)
    ANCHOR=pins
    atoms.clear()
    clauses[:]=[None]
    deps[:]=[None]
    assert __debug__
    raw = Path(__file__).with_name(name+'.trace').read_bytes()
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
            assert d in (0,1) and k in (1,2,3) and i in V
            assert len(s)==3*k+1 and s==sorted(set(s)) and set(s)<=set(V)
        else:
            raise ValueError(name)
        key=(kind,*ns)
        assert key not in atoms
        atoms[key]=len(atoms)+1
    count=steps=bounds=0
    for line in rows.splitlines():
        first,*uses=line.split('|')
        tag,*terms=first.split()
        ns=list(map(int,terms))
        used=set()
        if tag!='R':
            assert not uses
            cl=parse_base(tag,ns)
            if tag=="bound":bounds+=1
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
    print('Signed witnesses checked',bounds)
    print('Trace SHA-256',sha256(raw).hexdigest())
    print('Atoms',len(atoms),'instantiated lemmas',len(seen)-count,'derived clauses',count)
    print('Applications',steps,'reachable rows',len(seen),'final clause empty')

if __name__=='__main__':
    main('wide',wide)
    main('thin',thin)
