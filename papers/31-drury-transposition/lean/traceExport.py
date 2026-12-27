from pathlib import Path
import json,sys,re,shlex
roots=set(re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M))
cmd=Path('external.sh').read_text().split(' Transposition -- ')[1].split(' >')[0]
assert set(shlex.split(cmd))==roots and len(shlex.split(cmd))==len(roots)
file=Path(sys.argv[1])
ns={0:''}
proved=set()
axioms=set()
for line in file.open():
 if line.startswith('{"in":'):
  a=json.loads(line)
  if "str" in a:
   x=a['str']
   ns[a['in']]=(ns[x['pre']]+'.' if x['pre'] else '')+x['str']
  else:
   x=a['num']; ns[a['in']]=ns[x['pre']]+'.'+str(x['i'])
 elif line.startswith('{"thm":'):
  n=json.loads(line)['thm']['name']
  proved.add(ns[n])
 elif line.startswith('{"axiom":'):axioms.add(ns[json.loads(line)['axiom']['name']])
print(len(roots),'requested',len(proved),'theorems in closure',len(roots-proved),'missing',list(roots-proved)[:10],axioms)
assert not (roots-proved)
assert axioms=={'Classical.choice','propext','Quot.sound'}
