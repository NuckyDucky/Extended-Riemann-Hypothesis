from pathlib import Path
import subprocess,hashlib,json,re
commit="8c0a563b1111f17ba8d343f4310eec0736c9bdf8"
folder='verification/liu-cylinder/research/prime-orb/comparison/'
records={}
s='import PrimeOrbNear29\nimport Mathlib.Combinatorics.Hall.Basic\nimport OAI.NumberTheory.Transcendence.Tensor.Diagonal.PatchStraighten\n'
for k in 'Parity Digits Equivalence Erasure Tile RowCover Matching'.split():
 name=folder+'Orb'+k+'.lean'
 b=subprocess.check_output(['git','-C','../../grand-rh-publish','show',commit+':'+name])
 original=b.decode()
 s+='\n-- '+name+'\n'
 records[name]={'sha256':hashlib.sha256(b).hexdigest(),'imports':re.findall(r'^import .*$',original,re.M),'start':s.count('\n')+1}
 s+=re.sub(r'^import .*$', '',original,flags=re.M)+'\n'
Path('MatchOriginal.json').write_text(json.dumps({'commit':commit,'records':records},indent=2))
Path('MatchingOriginal.txt').write_text(s,encoding='utf8')
