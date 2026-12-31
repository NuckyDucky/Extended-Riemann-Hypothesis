from pathlib import Path
import subprocess,json,re,hashlib
p=Path('MatchInput.json')
data=json.load(p.open())
src=Path('Matching.lean').read_text('utf8')
for filename,record in data['records'].items():
 original=subprocess.check_output(['git','-C','../../grand-rh-publish','show',data['commit']+':'+filename])
 assert hashlib.sha256(original).hexdigest()==record['sha256']
 text=re.sub(r'^import .*$', '',original.decode('utf8'),flags=re.M)
 if filename.endswith('OrbEquivalence.lean'):
  text=text.replace('  simpa only [target,CylinderTest.read,Int.cast_ite,Int.cast_one,Int.cast_zero] using offer a b c d','  by_cases hh : a = c ∧ b = d <;> simpa [target,CylinderTest.read,hh] using offer a b c d')
  record['adaptation']='split equality explicitly to align Decidable instances'
 i=src.index(text)
 record['start']=src[:i].count('\n')+1
 record['end']=record['start']+len(text.splitlines())-1
print(len(data['records']),'source bodies verified')
data['checked_file']='Matching.lean'
data['sha256']=hashlib.sha256(Path('Matching.lean').read_bytes()).hexdigest()
p.write_text(json.dumps(data,indent=2))
