"""Check both Lean exports against all named theorems and the foundation list."""
from pathlib import Path
import json,sys,re,shlex
std={'Classical.choice','propext','Quot.sound'}
def inspect(group):
 if group=='sk':
  hdr,mod,lib,file='SkAudit.lean','C.Skew','C','skew-proof.ndjson'
 else:
  assert group=='k'
  hdr,mod,lib,file='Audit.lean','Chiral','K','complex-proof.ndjson'
 source=[]
 files=sorted(Path(lib).glob('*.lean'))
 if group=='k':files+=[Path('Chiral.lean')]
 for f in files:
  ns=[]
  for line in f.read_text().splitlines():
   if line.startswith('namespace '):ns.append(line.split()[1])
   if line.startswith('end '):assert ns.pop()==line.split()[1]
   m=re.match(r'(?:@\[.*?\] )?theorem ([^ ]+)',line)
   if m:source.append('.'.join(ns+[m[1]]))
   else:assert not re.search(r'\b(theorem|lemma)\b',line),line
  assert not ns
 roots=set(re.findall(r'^#print axioms (\S+)',Path(hdr).read_text(),re.M))
 assert roots==set(source) and len(source)==len(roots)
 cmd=Path(group+'_export').read_text().split(' '+mod+' -- ')[1].split(' >')[0]
 assert set(shlex.split(cmd))==roots and len(shlex.split(cmd))==len(roots)
 ns={0:''}
 proved=set()
 axioms=set()
 for line in (Path('.lake')/file).open():
  if line.startswith('{"in":'):
   a=json.loads(line)
   if "str" in a:
    x=a['str']
    ns[a['in']]=(ns[x['pre']]+'.' if x['pre'] else '')+x['str']
   else:
    x=a['num']
    ns[a['in']]=ns[x['pre']]+'.'+str(x['i'])
  elif line.startswith('{"thm":'):
   n=json.loads(line)['thm']['name']
   proved.add(ns[n])
  elif line.startswith('{"axiom":'):
   axioms.add(ns[json.loads(line)['axiom']['name']])
 print(mod,len(roots),'requested',len(proved),'theorems in closure',len(roots-proved),'missing',sorted(axioms))
 assert not (roots-proved)
 assert axioms==std
 return roots
if __name__=='__main__':
 for group in sys.argv[1:] or ['sk','k']:inspect(group)
