import re,hashlib,json,subprocess,sys,csv
from pathlib import Path
def sha(p):return hashlib.sha256(Path(p).read_bytes()).hexdigest()
commit='8c0a563b1111f17ba8d343f4310eec0736c9bdf8'
def original(name):
 path='verification/grand-rh/'+name+'.lean'
 raw=subprocess.check_output(['git','-C','../../grand-rh-publish','show',commit+':'+path])
 body=raw.decode('utf8').split('\n',1)[1].strip()
 return dict(path=path,sha256=hashlib.sha256(raw).hexdigest(),body=body)
sources={k:original(k) for k in ['JointPrice','BoxRounding']}
out=[]
for mod,log in zip(sys.argv[1::2], sys.argv[2::2]):
 p=Path(mod+'.lean')
 s=p.read_text('utf8')
 l=Path(log).read_text('utf8')
 assert not re.search(r'\b(sorry|unsafe|axiom|admit|native_decide)\b',s),p
 assert l.rstrip().endswith('exit=0') and 'error' not in l and 'sorryAx' not in l,log
 reports=re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]",l)
 assert len(reports)==l.count('depends on axioms:')==s.count('#print axioms')
 for name,a in reports:assert set(i.strip() for i in a.split(','))<=set(['propext','Classical.choice','Quot.sound'])
 key=hashlib.sha256(str(p.resolve()).lower().encode()).hexdigest()
 receipt=Path('../../lean-research-engine/.data/projects/checked')/key/sha(p)/'receipt.json'
 d=json.load(receipt.open())
 assert d['source']==str(p.resolve()) and d['module']==mod and d['sha256']==sha(p) and not d['libraries']
 history={}
 for k,original in sources.items():
  if 'namespace GrandRH.'+k in s:
   i=s.index(original['body'])
   history[k]=dict(commit=commit,start=s[:i].count('\n')+1,**{a:b for a,b in original.items() if a!='body'})
 out.append(dict(module=mod,file=str(p),sha256=sha(p),checker='L37/Check-SharedLean.ps1',imports=re.findall('^import (.+)$',s,re.M),log=log,log_sha256=sha(log),exit=0,receipt=str(receipt.resolve()),receipt_sha256=sha(receipt),historical_bodies=history,reports=[n for n,a in reports]))
 print(mod,len(reports))
Path('Results.json').write_text(json.dumps(out,indent=2),encoding='utf8')
print('distinct names',len(set(n for r in out for n in r['reports'])))
