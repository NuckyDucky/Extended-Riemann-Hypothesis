from Inventory import *
import json,subprocess
commit="8c0a563b1111f17ba8d343f4310eec0736c9bdf8"
def git(*args):
 return subprocess.check_output(["git","-C",str(work/'grand-rh-publish'),*args])
tree={}
for line in git('ls-tree','-r',commit).decode().splitlines():
 mode,name=line.split('\t',1)
 tree.setdefault(Path(name).name,[]).append((name,mode.split()[-1]))
def current(p):
 d=p.read_bytes().replace(b'\r\n',b'\n')
 h=hashlib.sha1(b'blob '+str(len(d)).encode()+b'\0'+d).hexdigest()
 return next((n for n,v in tree.get(p.name,[]) if v==h),'')
root=work/'orb-reader30/verification/prime-orb-phase2'
for p in (root/'work').rglob('*.lean'):files.setdefault(p.stem,p)
manifest={r['module']:r for r in csv.DictReader((root/'Sources.tsv').open(encoding='utf8'),delimiter='\t')}
for p in (pub/'8f36f5432b59/verification/liu-cylinder/research/prime-orb').rglob('*.lean'):files.setdefault(p.stem,p)
files.update(Price=Path('Price.lean'),Matching=Path('Matching.lean'),Sparse=Path('Sparse.lean'),Pivot=Path('Pivot.lean'),Vanishing=Path('Vanishing.lean'),Boxes=Path('Boxes.lean'))
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()
lib=Path(json.load(open('Pin.json'))['project_lib'])
checked={r['module']:r for r in json.load(open('Results.json'))}
def record(module,pat):
 p=files[module]
 source=p.read_text('utf8')
 ns=[]
 found=[]
 for n,l in enumerate(source.splitlines(),1):
  if l.startswith('namespace '):ns.append(l.split()[1])
  if l.startswith('end ') and ns and ns[-1]==l.split()[1]:ns.pop()
  m=re.match(r'^(?:theorem|def|lemma|structure) ([^ :(]+)',l)
  if m and re.fullmatch(pat,m[1]):found.append('.'.join(ns+[m[1]])+':'+str(n))
 if not found:print('unmatched',module,pat)
 ref=manifest.get(module,{})
 art=lib/(module+'.olean')
 digest=sha(p)
 evidence=[]
 if ref and ref['source_sha256']==digest:evidence+=['Sources.tsv '+ref['evidence']]
 if art.exists() and ref.get('local_olean_sha256')==sha(art):evidence+=['same olean in Pin']
 if module in checked:
  assert digest==checked[module]['source_sha256']
  logs=[Path(checked[module]['check'])]
 else:logs=[q for q in (work/'orb-phase2-29').rglob(module+'*.log') if q.stem.startswith(module+'-')]
 for log in sorted(logs,reverse=True):
  if not log.exists():continue
  t=log.read_text('utf8',errors='replace')
  if 'depends on axioms' in t and 'sorryAx' not in t and 'error:' not in t:
   evidence.append(str(log)+(" verified Git" if current(log) else ""));break
 for log in (root/'reports').rglob(module+'*.log'):
  if log.stem==module or log.stem.startswith(module+'-'):
   if current(log):evidence.append('public report '+current(log))
 if module in ['OrbMatching','OrbEquivalence'] and 'Matching' in checked:evidence.append('adapted file '+checked['Matching']['check'])
 if module in ['OrbSeparation','OrbFourSupply','OrbFour','OrbDense','PrimeOrbEnergy29']:evidence.append('loaded report boxes5.log')
 if module in ['OrbFourSupply','PrimeOrbCofinal29']:evidence.append('loaded report price1.log')
 imports=' '.join(re.findall(r'^import (.*)$',source,re.M))
 return [current(p),module,','.join(found),str(p),imports,digest,' | '.join(evidence) or 'source only']
rows={}
for l in Path('Matches.txt').read_text('utf8').splitlines():
 label,facts,note=l.split(';')
 rows[label]=[facts,note]
anchors=[r for r in csv.DictReader((work/'orb-integrated30/verification/Anchors.tsv').open(encoding='utf8'),delimiter='\t') if re.match(r'orb\.([2-9]|10)\.',r['destination'])]
assert set(rows)==set(r['label'] for r in anchors)
with open('Coverage.tsv','w',encoding='utf8',newline='') as f:
 wr=csv.writer(f,delimiter='\t')
 wr.writerow(['number','label','paper','scope','public commit path (normalized LF)','module','declarations and lines','source','imports','source sha256','receipt'])
 for r in sorted(anchors,key=lambda r:list(map(int,r['number'].split('.')))):
  label=r['label'];facts,note=rows[label]
  items=[record(*a.split(':')) for a in facts.split()] or [['']*7]
  for row in items:wr.writerow([r['number'],label,r['source']+':'+r['line'],note]+row)
