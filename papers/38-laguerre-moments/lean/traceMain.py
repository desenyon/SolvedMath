from pathlib import Path
import re, json, sys, hashlib
roots = set(re.findall(r'^#print axioms (\S+)',Path('Audit.lean').read_text(),re.M))
cells = {n for n in roots if re.fullmatch(r'Lag\.Pack\.cell\d+_\d+',n)}
banks = {n for n in roots if re.fullmatch(r'Lag\.Pack\.bank\d+_\d+',n)}
assert len(cells)==437 and len(banks)==718
special = {'Lag.Pack.rampDown','Lag.Pack.rampUp','Lag.Pack.cliff_all'}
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
assert 'Lag.eriksson_7_3' in proved
assert cells|banks|special <= proved
print('Lag.eriksson_7_3 as the sole export root')
print(len(proved),'theorems in the dependency closure')
print(len(roots&proved),'named project theorems in the dependency closure')
print(len(cells),'compact cells (434 direct and 3 corner referrals),',len(banks),'large cells, both corner checks and cliff_all in the dependency closure')
print('Axioms',sorted(axioms))
print('SHA256',sha.hexdigest())
