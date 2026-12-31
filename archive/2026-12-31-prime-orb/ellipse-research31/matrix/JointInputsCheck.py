from pathlib import Path
import sys, json, hashlib, sqlite3
base=Path(__file__).resolve().parent
engine=base.parents[1]/'lean-research-engine'
sys.path.insert(0,str(engine))
from adapters.project_inputs import inputs
from adapters.project_files import HOME
def J(f):return json.loads(Path(f).read_text('utf-8-sig'))
def H(f):return hashlib.sha256(Path(f).read_bytes()).hexdigest()
def dump(stem,obj):(base/('JointInputs'+stem+'.json')).write_text(json.dumps(obj,indent=2)+'\n',encoding='utf-8')
flow=J(base/'JointInputsBefore.json')
assert H(flow['evidence']['receipt'])==flow['receipt']['sha256']
cap=J(flow['evidence']['receipt'])
old=list(map(Path,cap['libraries']))
db=sqlite3.connect((engine/'.data/research.db').as_uri()+'?mode=ro',uri=True)
db.execute('PRAGMA query_only=ON')
def inspect(root):
    try:
        r=inputs(db,[root])
    except ValueError as ex:
        return str(ex)
    return r[root][1] if root in r else 'outside catalogue input classifier'
results={str(i):dict(root=str(root),classification=inspect(root)) for i,root in enumerate(old,1)}
dump('Old',results)
for i,r in results.items():
    c=r['classification']
    print(i,c if isinstance(c,str) else c['match'])
pins=J(base/'JointInputsPins.json')
new=list(dict.fromkeys(Path(p['project_libs'][0]) for p in pins.values()))
for p in pins.values():
    for lib in p['project_libs'][1:]:
        if Path(lib) not in new:new.append(Path(lib))
for p in pins.values():
    order=[new.index(Path(l)) for l in p['project_libs']]
    assert sorted(order)==order
def first(roots,filename):
    return next((r/filename for r in roots if (r/filename).is_file()),None)
cert={}
merged={}
for m,p in pins.items():
    assert p['evidence']=='loaded' and p['toolchain']=='4.37.0'
    assert H(p['manifest'])==p['sha256']
    info=J(p['manifest'])
    assert info['revision']==p['revision']
    key=m+'.olean'
    a,b=first(old,key),first(new,key)
    d=info['lib'][key]
    assert H(a)==H(b)==d
    cert[m]=dict(old=old.index(a.parent)+1,new=new.index(b.parent)+1,sha256=d,same_file=a.samefile(b),project=p['project'],revision=p['revision'])
    for k,v in info['lib'].items():
        assert merged.setdefault(k,v)==v,k
allfiles={}
for k,v in merged.items():
    a,b=first(old,k),first(new,k)
    assert H(b)==v
    allfiles[k]=dict(digest=v,old=next(i for i,r in enumerate(old,1) if r/k==a) if a else None,new=next(i for i,r in enumerate(new,1) if r/k==b),matched=H(a)==v if a else None)
matches=sum(x['matched']==True for x in allfiles.values())
print('overlaps',matches,'of',len(merged))
print('mismatch', [k for k,v in allfiles.items() if v['matched']==False][:12])
print('missing', [k for k,v in allfiles.items() if v['matched']==None][:12])
resolved=[inspect(r) for r in new]
print([v if isinstance(v,str) else v['match'] for v in resolved])
assert all(isinstance(v,dict) for v in resolved[:-1]) and new[-1].name=='lib' and new[-1].parent.name=='unified20'
dump('Evidence',dict(modules=cert,roots=resolved,families=allfiles))
dump('',list(map(str,new)))

