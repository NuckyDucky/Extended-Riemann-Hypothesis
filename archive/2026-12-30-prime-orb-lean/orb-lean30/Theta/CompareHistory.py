"""Compare imported sources with the pinned unified inventory, for discovery.
The Lean kernel and its #print axioms output remain separate evidence.
"""
from pathlib import Path
import hashlib,json,re
p=json.loads(Path('Verified.json').read_text(encoding='utf-8-sig'))
inventory=Path(p['manifest']).read_bytes()
assert hashlib.sha256(inventory).hexdigest()==p['revision']
s=json.loads(inventory.decode('utf-8-sig'))
q=['Discriminant23ClassLogDerivative','DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation']
seen=set()
missing=[]
mismatch=[]
while q:
 k=q.pop()
 if k in seen or k.split('.')[0] in ('Mathlib','Lean','Std','Init','Batteries','Aesop','Qq','Plausible'):continue
 seen.add(k)
 if k not in s:
  missing.append(k)
  continue
 f=Path(s[k]['source'])
 if not f.exists():mismatch.append(k);continue
 b=f.read_bytes()
 if hashlib.sha256(b).hexdigest()!=s[k]['sha'].lower():mismatch.append(k)
 q.extend(re.findall(r'^(?:public |private |meta |public meta )*import\s+([A-Za-z0-9_\'.]+)',b.decode('utf-8-sig'),re.M))
print(len(seen),'nonstandard modules')
print('missing',len(missing),missing[:14])
print('mismatch',len(mismatch),mismatch[:14])
print('TauCeti',len([k for k in seen if k.startswith('TauCeti')]))
Path('HistorySources.txt').write_text('\n'.join(sorted(seen))+'\n',encoding='utf8')
