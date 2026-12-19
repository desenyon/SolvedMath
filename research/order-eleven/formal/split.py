"""Split the certificate into proof modules with bounded elaboration work."""
from pathlib import Path
import sys
source=Path(sys.argv[1])
atoms,entries=source.read_text().split('\n#\n')
Path('atoms.txt').write_text(atoms+'\n')
rows=entries.splitlines()
derived=next(i for i,s in enumerate(rows) if s.startswith('R'))
assert rows[-1].startswith('R|')
initial=[]
batches=[]
def block(base,s,t):
    part=initial if base else batches
    name=('Initial' if base else 'Chain')+f'{len(part):02}'
    imports=['DeriveEleven'] if base else (part[-1:] or initial)
    part.append(name)
    Path(name+'.txt').write_text('\n'.join(rows[s:t])+'\n')
    source=''.join(f'import {d}\n' for d in imports)
    source+='''
open Lean Triangle.Strict.Order11

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
run_cmd do
  let data ← IO.FS.readFile "'''+name+'''.txt"
  Lean.Elab.Command.liftCoreM (Emit.'''+('facts' if base else 'deductions')+f' {s+1} data)\n'
    Path(name+'.lean').write_text(source)
    print(name,s+1,t,sum(r.count('|') for r in rows[s:t]))
i=0
for tag in ['one','diagonal','cost','bound','R']:
    j=next(k for k in range(i,len(rows)) if rows[k].split('|',1)[0].split(' ',1)[0]==tag)
    while i<j:
        stop=min(i+8500,j)
        block(True,i,stop)
        i=stop
assert i==derived
count=0
for j in range(derived,len(rows)):
    count+=rows[j].count('|')
    if count>=220000 or j==len(rows)-1:
        block(False,i,j+1)
        count=0
        i=j+1
Path('ProofEleven.lean').write_text(f'''import {batches[-1]}

namespace Triangle.Strict.Order11

theorem impossible (b : Opt) : False := Refutation.c{len(rows)} b

end Triangle.Strict.Order11
''')
