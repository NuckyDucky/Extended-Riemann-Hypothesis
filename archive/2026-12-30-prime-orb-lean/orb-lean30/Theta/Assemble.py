"""Assemble the optional self-contained Appendix B extension.

Read only checked local source texts for the two earlier components.
Names are isolated under OrbThetaFull30. No external imports or builds
other than the declared Mathlib modules are involved.
"""
from pathlib import Path
from hashlib import sha256
files=['Theta.lean','ThetaTail.lean','ThetaPanel-snippet.txt','Growth.txt','Factor.txt',
       'Variable-link.txt','Compact.txt','Mellin.txt','Decay.txt','Entire.txt','Regroup.txt',
       'Normalization.txt','EndJoin.txt','EndResult.txt','DigitLink.txt','Adapter.txt','HighNode.txt','Continued.txt']
checked={name:digest for digest,name in (x.split('  ',1) for x in Path('Receipts.txt').read_text().splitlines())}
imports=['import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne','import Mathlib.Analysis.MellinTransform','import Mathlib.Tactic.LinearCombination',
 'import Mathlib.Analysis.Normed.Group.FunctionSeries','import Mathlib.Topology.Algebra.InfiniteSum.Real']
bodies=[]
for f in files:
    p=Path(f)
    if f=='EndResult.txt' and not p.exists():continue
    if f in checked: assert sha256(p.read_bytes()).hexdigest().lower()==checked[f].lower()
    b=[]
    for l in p.read_text(encoding='utf-8-sig').splitlines():
        if l.startswith('import '):
            if l.startswith('import Mathlib.'):imports.append(l)
            else:assert l in ['import Theta','import ThetaTail']
        else:b.append(l)
    bodies.append('-- '+f+'\n'+'\n'.join(b).replace('OrbTheta30','OrbThetaFull30').strip()+'\n')
out='\n'.join(sorted(set(imports)))+'\n\n'+'\n'.join(bodies)
out=out.replace('(List.range 16).map fun j => 10^21 *','(List.range 16).map fun (j : ℕ) => 10^21 *')
Path('ThetaFull.lean').write_text(out,encoding='utf8')


