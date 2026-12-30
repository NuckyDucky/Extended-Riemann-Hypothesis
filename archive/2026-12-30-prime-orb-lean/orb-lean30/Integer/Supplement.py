"""Read final check output only. Never build or mutate shared files."""
import re,hashlib,json
from pathlib import Path
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
import sys
table=[(name,log,'Pin.json') for name,log in zip(sys.argv[1::2],sys.argv[2::2])]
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
Path('Supplement.json').write_text(json.dumps(out,indent=2))

import csv
old=list(csv.reader(Path("Coverage.tsv").read_text('utf8').splitlines(),delimiter="\t"))
rows=[]
def add(label,module,scope,names):
 result=next((x for x in out if x["module"]==module),None)
 if not result:return
 lines=Path(result["source"]).read_text('utf8').splitlines()
 loc=[]
 for name in names.split():
  assert name in result["reports"],name
  short=name.rsplit(".",1)[-1]
  matches=[i+1 for i,l in enumerate(lines) if l.startswith("theorem "+short+" ")]
  line=matches[-1] if name.startswith(("PrimeOrb.Unequal.","Orb30.Cut.")) else matches[0]
  loc.append(f"{name}:{line}")
 orig=next((r[:3] for r in old if r[0]==label),[label,"onecut","Determinant.tex:3–21"])
 rows.append(orig+[scope,"private",module,",".join(loc),result["source"],",".join(result["imports"]),result["source_sha256"],result["check"]+" | Supplement.json | Pin.json"])
add("4.3","Complete","Exactly R columns. Pad with coefficient zero and apply sparse displacement and support restriction in one file.","Orb30.pad Orb30.legal_order")
add("5 prelude","Determinant","Exact degree, mass, span rank, both factor bounds, mixed column order, separation at 2+ceil(10/delta)."," ".join("Orb30.Cut."+k for k in "exact_mass exact_degree specialize expand mixed_zero order factors span_rank target_det vanish_order factorial_bound determinant_test".split()))
add("6.1","Ranges","Unequal-side mask lifted to all four-site products. No bound needed on V.","Orb30.Strips.embed Orb30.Strips.unequal")
add("6.2","Ranges","Equal-side four-site test with the stated exponent and arbitrary V.","Orb30.Strips.equal")
add("6.3","Ranges","Both orientations. Numerical cases appear earlier in the same source.","PrimeOrb.Unequal.orient_choice "+" ".join("PrimeOrb.UnequalFit.height"+k for k in "37 27 7286 749 65132 22775".split()))
add("6.4","Ranges","All six heights via unequal widths."," ".join("PrimeOrb.Unequal.height"+k for k in "37 27 7286 749 65132 22775".split()))
add("9.11","Ranges","Grid extraction and simultaneous powers via the historical schedules.","PrimeOrb.Schedules.grids PrimeOrb.Schedules.simultaneous_powers")
with open("Supplement.tsv","w",encoding="utf8",newline="") as f:
 writer=csv.writer(f,delimiter="\t")
 writer.writerows([old[0]]+rows)

