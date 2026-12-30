"""Save the evidence summary only after the full check passes."""
from pathlib import Path
import re
import hashlib
import sys
if not __debug__:raise RuntimeError('Enable assertions')
logfile=Path('ThetaCertified-'+sys.argv[1]+'.log')
log=logfile.read_text(encoding='utf-8-sig')
proof=Path('ThetaCertified.lean').read_text(encoding='utf8')
assert log.strip().endswith('exit=0')
assert all(key not in log for key in ['sorryAx','error:', 'error(', 'failed'])
assert not re.search(r'\b(sorry|native_decide|admit|unsafe|axiom)\b',proof)
axioms=[s for s in log.splitlines() if s.startswith("'OrbTheta")]
assert len(axioms)==proof.count('#print axioms ')==len(re.findall('^theorem ',proof,re.M))
assert len(axioms)==len(set(a.split("'")[1] for a in axioms))
grid_sha={name:digest for digest,name in (line.split() for line in Path('GridSHA.txt').read_text().splitlines())}
assert len(grid_sha)==8
for key,digest in grid_sha.items():
 data=proof.split('def '+key+' : List (List ℕ) :=')[1].split('theorem exact'+key[4:])[0].strip()
 assert hashlib.sha256(data.encode()).hexdigest()==digest
assert all('depends on axioms: [propext]' in s or 'depends on axioms: [propext, Classical.choice, Quot.sound]' in s or
           'does not depend on any axioms' in s or 'depends on axioms: [propext, Quot.sound]' in s or 'depends on axioms: [propext, Classical.choice]' in s for s in axioms)
locator=['module\tname\tline\tdeclaration\taxioms']
decl={};seen=[]
for i,line in enumerate(proof.splitlines(),1):
 if line.startswith('namespace '):
  seen.append(line.split()[1])
 elif line.startswith('end ') and seen and line.split()[1]==seen[-1]:
  seen.pop()
 elif line.startswith('theorem '):
  name='.'.join(seen+[line.split()[1]])
  assert name not in decl,name
  decl[name]=(i,line)
for a in axioms:
 key=a.split("'")[1]
 i,line=decl[key]
 locator.append(f"ThetaCertified\t{key}\t{i}\t{line}\t{a.split(chr(39))[2].strip()}")
Path('LocatorCertified.tsv').write_text('\n'.join(locator)+'\n',encoding='utf8')
Path('AxiomsCertified.txt').write_text('\n'.join(axioms)+'\n',encoding='utf8')
print(len(axioms),'axiom checks')
assert 'OrbThetaField.theta_pole' in decl
detail='For the analytic continuations of the quadratic and sextic Dedekind series at discriminant −23, the primary logarithmic derivative has a simple pole with negative odd integral residue at an ordinate strictly between 2.87133975 and 2.87133995, and the quadratic and class factors are nonzero on both closed harmonic intervals.'
row='B.1\tExact\tOrbThetaField.theta_pole,OrbThetaField.continued_spec\tThetaCertified.lean\t'+detail
header='number\tscope\tdeclarations\tsource\tdetail'
d=Path('CertifiedNotes.txt').read_text(encoding='utf8')
d+='\n## Evidence\n\nThe gated check is '+str(logfile)+' and the locator lists '+str(len(axioms))+' public theorem declarations. Every reported dependency is among propext, Classical.choice and Quot.sound.\n\n'
for key,(i,line) in decl.items():
 if i>4818 or key.split('.')[-1] in ('analytic_pole','arithmetic_pole','halfPlane_pole','of_series'):
  d+=f'* {i}  `{key}`\n'
Path('CoverageCertified.md').write_text(d,encoding='utf8')
Path('Ledger.tsv').write_text(header+'\n'+row+'\n',encoding='utf8')
names=['ThetaCertified.lean',str(logfile),'AxiomsCertified.txt','CoverageCertified.md','Prior-Bridge.md','GridSHA.txt','LocatorCertified.tsv','Ledger.tsv',
 'Verified.json','CompareHistory.py','CompareHistory.log','MatchingSources.json','HistorySources.txt','ThetaFields.lean','ThetaFields-1.log','Shadow.py','Shadow.log','RecordCertified.py']
Path('ReceiptsCertified.txt').write_text(''.join(hashlib.sha256(Path(n).read_bytes()).hexdigest()+'  '+n+'\n' for n in names))
