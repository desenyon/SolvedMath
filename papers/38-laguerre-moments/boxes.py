"""Cross-check the box subdivision directly from the Lean statements."""
from pathlib import Path
from itertools import combinations
from math import prod
import re
axis=2**41
xhi=21703509934080
bounds={'normal':((0,9*axis),(0,xhi),(0,axis)),
        'Zoned false':((3*axis,32*axis),(0,xhi),(0,axis)),
        'Zoned true':((0,axis//32),(0,xhi),(0,axis))}
boxes={k:[] for k in bounds}
corner=0
for path in sorted(Path('L').glob('*.lean')):
 if not re.fullmatch(r'(Field|Bank)\d\d',path.stem):continue
 lines=path.read_text().splitlines()
 for i,s in enumerate(lines):
  if not s.startswith('theorem '):continue
  cat=next(k for k in bounds if k in s)
  a=tuple((int(x),int(y)) for x,y in re.findall(r'⟨(\d+),(\d+)⟩',s))
  assert len(a)==3 and all(c<=x<y<=d for (x,y),(c,d) in zip(a,bounds[cat]))
  if 'normal_side' in lines[i+1]:
   assert cat=='normal' and a[0][1]*128<=9*axis and a[1][0]*100>=979*axis
   assert a[2][1]*256<=axis or a[2][0]*256>=255*axis
   corner+=1
  else:assert 'decide +kernel' in lines[i+1]
  boxes[cat].append(a)
def volume(a):return prod(y-x for x,y in a)
assert corner==3 and list(map(len,boxes.values()))==[437,582,136]
for k,A in boxes.items():
 for a,b in combinations(A,2):
  assert any(x>=v or y<=u for (x,y),(u,v) in zip(a,b))
 assert sum(map(volume,A))==volume(bounds[k])
 print(k,len(A),'boxes with disjoint interiors and correct total volume')
print('Corner referrals',corner)
