"""Reconstruct the 82 proofs and relabeling table, then compare with Lean sources.
Run with --write in a scratch copy to regenerate these files.
"""
from pathlib import Path
import sys,json
from collections import Counter
from itertools import product,permutations
if not __debug__:raise RuntimeError("Run with assertions enabled")
proof=Path(__file__).resolve().parent
data=json.loads((proof/'merge.json').read_text())
def match_file(name,text):
    path=proof/name
    if '--write' in sys.argv:path.write_text(text)
    assert text.encode()==path.read_bytes(),name
def mat(D):return '(five '+' '.join('true' if i in D else 'false' for i in range(5))+')'
def layout(tag):return [set() if s=='-' else set(map(int,s)) for s in tag.split(',')]
def graph(O):return '(five '+' '.join(mat(D) for D in O)+')'
head="""import Branch

/-! Generated from the integer coefficients in merge.json.
Each row is a theorem about the actual graph. Check all columns
of each combined inequality by kernel reduction. -/
namespace Triangle.Strict.Five
open scoped Classical
variable {V : Type} [Fintype V] {r : V → V → Prop}
  {x y : V} {p q : V → ℤ} {a : ℤ}

set_option maxHeartbeats 0
set_option maxRecDepth 8192

"""
tail="""
end Triangle.Strict.Five
"""
def base(O):
 t=[]
 for mask in range(32):
    D=[i for i in range(5) if mask & (1<<i)]
    M=mat(D)
    t.extend([f'(b.joint {M})',f'(b.partialCost {M})'])
    if len(D)==1 and not O[D[0]]:t.append(f'(b.sink {D[0]})')
 eq=['b.gap']+[f'(b.level {j})' for j in range(5)]
 for sign in ['positive','negative']:t+=[f'(b.{sign} {v})' for v in eq]
 return t
def body(node,t,indent,depth):
 if 'dual' in node:
    items=[f'(b.mul {k} {t[j]})' for j,k in node['dual']]
    expr=items[0]
    for h in items[1:]:expr='(b.combine '+expr+'\n'+indent+'     '+h+')'
    return indent+'apply b.impossible '+expr+'\n'+indent+'decide +kernel\n'
 D=node['D']
 name=f'h{depth}'
 if len(D)==node['t']:
    step='b.merge '+mat(D)
 else:
    assert len(D)==2 and node['t']==1
    step='b.splitMerge '+mat([D[0]])+' '+mat([D[1]])
 ans=indent+'rcases '+step+' with '+'|'.join([name]*len(node['cases']))+'\n'
 for child in node['cases']:
    src=body(child,t+[name],indent+'  ',depth+1)
    ans+=indent+'· '+src[len(indent)+2:]
 return ans
def one(n):
 tag=list(data)[n];O=layout(tag)
 return f"""-- Successor lists {tag}
def diagram{n:02d} : Diagram :=
  {graph(O)}
theorem reject{n:02d} (b : Problem r x y p q a diagram{n:02d}) : False := by
"""+body(data[tag],base(O),'  ',0)+'\n'
modules=[]
for offset in range(0,len(data),8):
 name=f'Group{offset//8:02d}'
 modules.append(name)
 match_file(name+'.lean',head+''.join(one(i) for i in range(offset,min(offset+8,len(data))))+tail)
def all_diags():
 for row in product(range(2),range(2),*([range(3)]*6)):
    E={(0,2),(1,2)}
    pairs=[(0,1),(3,4),(0,3),(0,4),(1,3),(1,4),(2,3),(2,4)]
    for (i,j),a in zip(pairs,row):
        if a:E.add((i,j) if a==1 else (j,i))
    yield row,E
def defect(E):
 V=set(range(5))
 if any((j,k) in E and (k,i) in E for i,j in E for k in V):return 'triangle'
 sinks=V-{i for i,j in E}
 if sinks and len(V-sinks-{i for i,j in E if j in sinks})<2:return 'sink'
 return 'none'
def images():
 out={}
 for i,t in enumerate(data):
    E={(u,v) for u,O in enumerate(layout(t)) for v in O}
    for p in permutations(range(5)):
        gp=frozenset((p[a],p[b]) for a,b in E)
        out.setdefault(gp,(i,p))
 return out
work=images()
directions=['.blank','.send','.receive']
table={}
for row,E in all_diags():
    item=work.get(frozenset(E))
    if item is None: assert defect(E)!='none'
    else:
        i,p=item
        perm='(five '+' '.join(map(str,p))+')'
        table[row]=f'⟨diagram{i:02d},{perm},@reject{i:02d}⟩'
def tree(prefix,idx=0):
    if len(prefix)==8:return table.get(prefix,'unused')
    args=[tree(prefix+(n,),idx+1) for n in range(3)]
    if len(set(args))==1:return args[0]
    return '(pick '+('deuvw'[idx])+''.join('\n'+'  '*(2+idx)+s for s in args)+')'
head='import Atlas\n'+''.join('import '+x+'\n' for x in modules)
head+="""
/-! The table proposes relabelings. Its default entry is arbitrary.
Kernel evaluation verifies every proposal on all surviving inputs. -/
namespace Triangle.Strict.Five
set_option maxHeartbeats 0
set_option maxRecDepth 8192
def unused : Entry := ⟨diagram00,id,@reject00⟩

"""
pages=[]
branches=[]
for num,(a,b,c) in enumerate(product(range(2),range(2),range(3))):
    loc=f"{str(bool(a)).lower()} {str(bool(b)).lower()} {directions[c]}"
    pages.append(f"""def page{num:02d} (d e u v w : Way) : Entry :=
  {tree((a,b,c))}

theorem covers{num:02d} : fitsPage {loc} page{num:02d} = true := by decide +kernel
""")
    branches.append(f'  · exact page_forbids covers{num:02d} d e u v w')
tail="""
theorem all_faces (a b : Bool) (c d e u v w : Way) :
    Forbidden (face a b c d e u v w) := by
  cases a <;> cases b <;> cases c
"""+'\n'.join(branches)+'\n\nend Triangle.Strict.Five\n'
match_file('Catalog.lean',head+'\n'.join(pages)+tail)

def tally(node):
    if 'dual' in node:return 1
    return sum(map(tally,node['cases']))
print('Recreated',len(data),'proofs with',sum(map(tally,data.values())),'leaves across',len(modules),'modules.')
print('Labeled assignments',dict(Counter(defect(E) for row,E in all_diags())))
print('Recreated all twelve pages of the relabeling table.')
