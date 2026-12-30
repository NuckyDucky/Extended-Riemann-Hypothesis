from pathlib import Path
import hashlib,io,json,re,zlib
here=Path(__file__).resolve().parent
saved=here/'evidence'
saved.mkdir(exist_ok=True)
log=(here/'PrimeOrbFlagScansAudit29-2.log').read_text(encoding='utf8')
read=lambda name:json.loads((here/name).read_bytes())
sums=lambda raw:hashlib.sha256(raw).hexdigest()
evidence=read('JoinedEvidence.json')
for f,h in evidence['library_sha256'].items():assert sums((here/f).read_bytes())==h
for name,c in evidence['captures'].items():
 assert sums(Path(c['source']).read_bytes())==c['sha256']
 assert sums(Path(c['receipt']).read_bytes())==c['receipt_sha256']
 for f,h in c['parts'].items():
  assert sums((Path(c['object_directory'])/f).read_bytes())==h
forbidden=set(read('Forbidden.json'))
direct={}
for name,total,oai,field,prime,axioms,required,excluded in re.findall(
 r'ROOT (\S+) count (\d+) missing 0 OAI (\d+) FieldTarget (\d+) PrimeOrb (\d+) axioms \[([^\]]+)\]\s+Checked (\d+) required names and (\d+) exclusions\.',log):
 ax=sorted(axioms.replace(',',' ').split())
 assert ax==['Classical.choice','Quot.sound','propext']
 direct[name]=dict(including_root=int(total),OAI=int(oai),FieldTarget=int(field),PrimeOrb=int(prime),axioms=ax,required=int(required),excluded=int(excluded))
assert len(direct)==12
groups={}
for group in ['OAI','PrimeOrb','FieldTarget']:
 hits=re.search(fr'All {group} names \[([^\]]+)\]',log)
 names=sorted(hits.group(1).replace(',',' ').split())
 assert not set(names).intersection(forbidden)
 groups[group]=names
assert len(groups['OAI'])==13
assert {n.split('.')[1] for n in groups['PrimeOrb']}==set("Flags FlagScans Box Rectangle Ordered LowHeight Eighths Halves Eighteenths QuaternionScan Sides Occupancy".split())
assert {n.split('.')[1] for n in groups['FieldTarget']}==set("Spire CylinderShop CylinderTest CylinderThesis AxisTables".split())
out=dict(including_root=direct,checked_names=groups,sources=len(evidence["captures"]))
graphs={}
for label in ['FlagScans','Flags']:
 wf=json.loads((saved/f'Workflow{label}.json').read_bytes()) if (saved/f'Workflow{label}.json').exists() else read(f'Workflow{label}.json')
 if not wf['safe_to_start_audit']:continue
 assert wf['source_sha256']==evidence['captures'][wf['module']]['sha256']
 assert wf['loaded']['matched'] and wf['graph']['state']=='ready'
 blob=Path(wf['evidence']['graph']).read_bytes()
 assert sums(blob)==wf['graph']['sha256']
 rows=[]
 for line in io.BytesIO(zlib.decompress(blob)):
  name,kind,owner,targets=line.decode('utf8').rstrip('\n').split('\t')
  rows.append((name,kind,owner,list(map(int,targets.split(','))) if targets else []))
 idx={row[0]:i for i,row in enumerate(rows)}
 assert len(idx)==len(rows)
 result={}
 for name,expected in direct.items():
  if name not in idx:
   assert label=='Flags' and name.startswith('PrimeOrb.FlagScans.')
   continue
  todo,visited=[idx[name]],set()
  while todo:
   i=todo.pop()
   if i in visited: continue
   visited.add(i)
   more=rows[i][3]
   assert all(0<=j<len(rows) for j in more)
   todo.extend(more)
  labels={rows[i][0] for i in visited}
  owners=sorted({rows[i][2] for i in visited})
  assert len(labels)==expected['including_root']
  assert not labels.intersection(forbidden)
  assert sorted(rows[i][0] for i in visited if rows[i][1]=='axiom')==expected['axioms']
  semantic={}
  for group,names in groups.items():
   used={n for n in labels if n.startswith(group+'.')}
   assert len(used)==expected[group] and used.issubset(names)
   semantic[group]=sorted(used)
  assert {rows[i][0] for i in visited if rows[i][2].startswith('OAI.') or rows[i][0].startswith('OAI.')}==set(groups['OAI'])
  assert not any('QuaternionTensor' in m for m in owners)
  supplement=[m for m in owners if m.split('.')[0] not in {'Init','Mathlib','Lean','Std','Batteries','Qq','Aesop','Plausible','ImportGraph','ProofWidgets','Cli'}]
  unclassified={m:sorted(rows[i][0] for i in visited if rows[i][2]==m
      and rows[i][0].split('.')[0] not in groups) for m in supplement}
  result[name]=dict(excluding_root=len(labels)-1,owners=len(owners),exceptions=supplement,
    other_names={m:names for m,names in unclassified.items() if names},names=semantic)
 graphs[label]=dict(project=wf['project'],revision=wf['loaded']['revision'],sha256=wf['graph']['sha256'],raw_sha256=sums(zlib.decompress(blob)),roots=result,forbidden=len(forbidden))
 print(label,len(result),'verified roots')
out['catalogue']=graphs
(saved/'ReviewCounts.json').write_text(json.dumps(out,indent=2,ensure_ascii=False)+'\n',encoding='utf8')
print(len(direct),'direct roots,',len(graphs),'catalogue graphs')
