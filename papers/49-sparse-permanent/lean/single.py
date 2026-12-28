from pathlib import Path
import re, json, sys, hashlib
roots = set(re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M))
names = {0:''}
proved,axioms=set(),set()
sha = hashlib.sha256()
for line in sys.stdin.buffer:
 sha.update(line)
 if line.startswith(b'{"in":'):
  r=json.loads(line)
  k=r.get('str',r.get('num'))
  names[r['in']]=(names[k['pre']]+'.' if k['pre'] else '')+(k['str'] if 'str' in k else str(k['i']))
 elif line.startswith(b'{"thm":'):
  proved.add(names[json.loads(line)['thm']['name']])
 elif line.startswith(b'{"axiom":'):
  axioms.add(names[json.loads(line)['axiom']['name']])
assert axioms=={'Classical.choice','propext','Quot.sound'}
print('Independent.sparse_permanent as the sole export root')
print(len(proved),'theorems in the dependency closure')
print(len(roots&proved),'of',len(roots),'named project theorems in the dependency closure')
print('Axioms',sorted(axioms))
print('SHA256',sha.hexdigest())
assert roots <= proved, sorted(roots - proved)
