"""Save the evidence summary only after the full check passes."""
from pathlib import Path
import re
import hashlib
import sys
if not __debug__:raise RuntimeError('Enable assertions')
logfile=Path('ThetaFull-'+sys.argv[1]+'.log')
log=logfile.read_text(encoding='utf-8-sig')
proof=Path('ThetaFull.lean').read_text(encoding='utf8')
assert log.strip().endswith('exit=0')
assert all(key not in log for key in ['sorryAx','error:', 'error(', 'failed'])
assert not re.search(r'\b(sorry|native_decide|admit|unsafe|axiom)\b',proof)
axioms=[s for s in log.splitlines() if s.startswith("'OrbThetaFull30.")]
assert len(axioms)==proof.count('#print axioms ')==len(re.findall('^theorem ',proof,re.M))
assert len(axioms)==len(set(a.split("'")[1] for a in axioms))
grid_sha={name:digest for digest,name in (line.split() for line in Path('GridSHA.txt').read_text().splitlines())}
assert len(grid_sha)==8
for key,digest in grid_sha.items():
 data=proof.split('def '+key+' : List (List ℕ) :=')[1].split('theorem exact'+key[4:])[0].strip()
 assert hashlib.sha256(data.encode()).hexdigest()==digest
assert all('depends on axioms: [propext]' in s or 'depends on axioms: [propext, Classical.choice, Quot.sound]' in s or
           'does not depend on any axioms' in s or 'depends on axioms: [propext, Quot.sound]' in s for s in axioms)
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
 locator.append(f"ThetaFull\t{key}\t{i}\t{line}\t{a.split(chr(39))[2].strip()}")
Path('Locator.tsv').write_text('\n'.join(locator)+'\n',encoding='utf8')
Path('AxiomsFull.txt').write_text('\n'.join(axioms)+'\n',encoding='utf8')
print(len(axioms),'axiom checks')
for name in ['CheckFull.log','CheckShort.log']:
 s=Path(name).read_text(encoding='utf-8-sig')
 assert s.strip().endswith('exit=0') and 'PASS:' in s
d=Path('CoverageFull-draft.txt').read_text(encoding='utf-8-sig')
d+="""

## Skipping the last 16 panels

At x in [15/4,4], exp x ≥ 42.4 so α exp x ≥ 55. The absolute value of the scaled compact integrand is ≤ 1/16 uniformly in t. Theorems `high_node`, `Quad.omit_last_block` and `Early.nodes` allow testing only the first 240 contributions against each original, unchanged full integer column with tolerance 255. CheckShort.py and CheckShort.log independently verify these shorter comparisons, with 30,720 node evaluations. This skips computing the last 2,048 real samples if proving column enclosures directly. It does not identify their individual rounded digits.

## Verification

"""
d+=f"Lean 4.37.0, pinned stable Mathlib only. Imports are at the head of ThetaFull.lean. The accepted command was L37/Check-SharedLean.ps1 -Source with the full path to ThetaFull.lean. See {logfile} and AxiomsFull.txt for {len(axioms)} axiom reports and the check status. Locator.tsv gives each public theorem name, line, declaration header and reported axioms. Assemble.py is optional for reconstruction. The single file contains all proof text. Earlier unsuccessful runs are diagnostics. No transitive historical audit is represented.\n\n"
d+="The following list gives locations of the additions in the exact combined source in ReceiptsFull.txt. For the complete theorem index see Locator.tsv.\n\n"
for n,line in enumerate(proof.splitlines(),1):
 if n<3370:continue
 m=re.match(r'(?:theorem|structure|def) (\S+)',line)
 if m:d+=f"* {n}  `{m.group(1)}`\n"
Path('CoverageFull.md').write_text(d,encoding='utf8')
names=['ThetaFull.lean',str(logfile),'AxiomsFull.txt','CoverageFull.md','Prior-Bridge.md','EarlierSHA.txt','AdditionalSHA.txt','GridSHA.txt','Locator.tsv',
       'CheckFull.py','CheckFull.log','CheckShort.py','CheckShort.log','Assemble.py']
Path('ReceiptsFull.txt').write_text(''.join(hashlib.sha256(Path(n).read_bytes()).hexdigest()+'  '+n+'\n' for n in names))



