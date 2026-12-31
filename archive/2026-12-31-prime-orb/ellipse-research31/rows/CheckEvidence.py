"""Read-only check of the exact source, compilation and pool identity."""
from pathlib import Path
import hashlib,json,re
if not __debug__: raise RuntimeError("Run without -O.")
here = Path(__file__).resolve().parent
def load(p): return json.loads((here/p).read_text("utf-8-sig"))
def hashp(p): return hashlib.sha256(Path(p).read_bytes()).hexdigest()
w=load("Workflow.json")
l=load("Links.json")
r=w['receipt']
f=here/'Rows31.lean'
assert w['project']==l['project']=='rows-6638630e1a'
assert w['name']=='E31.rows_eq' and w['module']=='Rows31'
assert r['state']=='matched' and r['source_sha256']==w['source_sha256']==hashp(f)=='e5ba5e76e15e097acfbb05c86cae905d1579e027209083e0ca19114ab3fad718'
assert l['evidence']=='build_receipt' and l['toolchain']=='4.37.0'
assert l['revision']==r['pin']=='6e94f55af1df566695ee0bd95f9666d8924786c50c500147e2f27e929fba06ac'
e=w['evidence']
capture=Path(e['capture'])
assert hashp(capture)==r['sha256']
c=load(capture)
assert c['libraries']==load('../../ellipse-inverse30/Libs.json')
assert c['module']=='Rows31' and c['sha256']==hashp(f) and f.samefile(c['source'])
m=Path(l['manifest'])
assert hashp(m)==l['sha256']
mdata=load(m)
assert mdata['revision']==r['pin'] and mdata['source']=={f.name:hashp(f)}
assert mdata['artifacts']==c['parts'] and mdata['evidence_files']['Rows31/0-receipt.json']==hashp(capture)
obj=Path(l['artifact_path'])/'Rows31.olean'
oh=hashp(obj)
pool=m.parent.parent/'objects437'/oh[:2]/oh
assert obj.samefile(pool) and oh==c['parts'][obj.name]==hashp(capture.parent/obj.name)
log=(here/'Check2.log').read_text('utf-8-sig')
names=re.findall(r"^'E31\.(\w+)' depends on axioms: \[propext, Classical.choice, Quot.sound\]$",log,re.M)
assert names==['row_identity','normRow_pos','row_shell','rows_exact','rows_generic','row_cover','rows_eq']
assert not re.search(r'error:|sorryAx|warning:',log)
assert not re.search(r'\b(sorry|admit|native_decide|axiom)\b',f.read_text("utf-8-sig"))
print(json.dumps(dict(result='PASS',source=hashp(f),object=oh,links=pool.stat().st_nlink,receipt=r,axioms_checked=names,graph_at_snapshot=w['graph']),indent=2))

