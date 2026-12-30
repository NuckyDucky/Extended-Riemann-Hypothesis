"""Read final check output only. Never build or mutate shared files."""
import re,hashlib,json
from pathlib import Path
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
table=[('Vanishing','check8.log','Pin.json'),('Boxes','boxes5.log','Pin.json'),('Pivot','pivot1.log','CyclePin.json')]
table.append(('Sparse','sparse2.log',None))
table.append(('Matching','match3.log','Pin.json'))
table.append(('Price','price1.log','Pin.json'))
out=[]
for module,log,pin in table:
 p=Path(module+'.lean')
 txt=Path(log).read_text('utf8')
 assert txt.rstrip().endswith('exit=0') and 'sorryAx' not in txt and 'error' not in txt,log
 source=p.read_text('utf8')
 assert not re.search(r'^\s*(axiom|admit|unsafe|sorry|native_decide)\b',source,re.M)
 reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",txt)
 assert len(reports)==txt.count('depends on axioms:'),log
 for n,ax in reports:assert set(a.strip() for a in ax.split(','))<=set(['propext','Classical.choice','Quot.sound'])
 result=dict(module=module,source=str(p),source_sha256=sha(p),check=log,check_sha256=sha(log),pin=pin,pin_sha256=sha(pin) if pin else None,reports=[n for n,_ in reports],exit=0)
 if pin:
  data=json.load(open(pin))
  result['revision']=data['revision']
  result['imports']=re.findall('^import (.+)$',source,re.M)
  result['direct_artifacts']={}
  for name in result['imports']:
   if name.startswith('Mathlib.'):continue
   for lib in data['project_libs']:
    file=Path(lib)/(name.replace('.','/')+'.olean')
    if file.exists():
     result['direct_artifacts'][name]=[str(file),sha(file)]
     break
   else:print('Not in private library',name)
 pathkey=hashlib.sha256(str(p.resolve()).lower().encode()).hexdigest()
 receipt=Path('../../lean-research-engine/.data/projects/checked')/pathkey/sha(p)/'receipt.json'
 data=json.load(receipt.open())
 assert data['source']==str(p.resolve()) and data['module']==p.stem and data['sha256']==sha(p)
 assert list(data['libraries'])==(json.load(open(pin))['project_libs'] if pin else [])
 result['receipt']=str(receipt.resolve())
 result['receipt_sha256']=sha(receipt)
 print(module,len(reports))
 out.append(result)
Path('Results.json').write_text(json.dumps(out,indent=2))
