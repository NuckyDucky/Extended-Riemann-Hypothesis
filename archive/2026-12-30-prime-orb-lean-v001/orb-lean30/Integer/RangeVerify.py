from pathlib import Path
import subprocess,json,re,hashlib
commit="8c0a563b1111f17ba8d343f4310eec0736c9bdf8"
def git(*args):
 return subprocess.check_output(["git","-C","../../grand-rh-publish",*args])
p=Path("Ranges.lean")
s=p.read_text('utf8')
records=[]
for rel in re.findall(r'^-- (.*orb-phase2-29.*\.lean)$',s,flags=re.M):
 path='verification/prime-orb-phase2/work/orb-phase2-29/'+Path(rel).relative_to('../../orb-phase2-29').as_posix()
 blob=git("show",commit+":"+path)
 x=blob.decode('utf8')
 if path.endswith('/Grids.lean'):
  x=x[:x.index('theorem separation : Separation')]
 body='\n'.join(l for l in x.splitlines() if not l.startswith('import '))
 i=s.index(body)
 records.append(dict(filename=path,start=s[:i].count('\n')+1,lines=len(body.splitlines()),raw_sha256=hashlib.sha256(blob).hexdigest()))
print(len(records),'historical source bodies verified excluding imports, Grids through simultaneous_powers')
Path("RangeInput.json").write_text(json.dumps(dict(commit=commit,file=p.name,sha256=hashlib.sha256(p.read_bytes()).hexdigest(),records=records),indent=2))
