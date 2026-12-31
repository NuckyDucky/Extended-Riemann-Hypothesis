"""Construct the merged proof from checked source and the new public lemmas.
No writes to the accepted inputs. No generated tactic or compiler hook.
"""
from pathlib import Path
from hashlib import sha256
p=Path('ThetaFull.lean')
assert sha256(p.read_bytes()).hexdigest()=='cc92304f2b40d9df4f6fd785b48884538937d8df5912a57f2a08a8a90b698ae4'
src=p.read_text(encoding='utf8')
extra=Path('ThetaNumerics.lean').read_text(encoding='utf8').split('-- KernelTest')[0]
def take(name):return Path(name+'.txt').read_text(encoding='utf-8-sig')
extra='\n'.join(line for line in extra.splitlines() if not line.startswith('import '))
text='import Mathlib.Tactic.IntervalCases\n'+src+extra+'\n'+take('Integrate')+'\n'+take('GridProof')
text=text.replace('OrbThetaFull30','OrbThetaComplete').replace('OrbThetaEval','OrbThetaNat')
text+='\nnamespace OrbThetaComplete\nopen Set Filter Topology\nnoncomputable section\n'
for old,new in [('analytic_pole','first_pole'),('halfPlane_pole','series_pole'),('arithmetic_pole','germ_pole')]:
 start=text.index('theorem '+old+' ')
 hdr=text[start:text.index(' := by',start) if old!='analytic_pole' else text.index(' :=\n  theta_transfer',start)]
 hdr=hdr.replace(old,new).replace(' (h : Nodes)','').replace(' (hn : Nodes)','')
 text+=hdr+' :=\n  '+old+(' h ' if old!='analytic_pole' else ' ')+'OrbThetaNat.nodes\n#print axioms '+new+'\n\n'
text+='end\nend OrbThetaComplete\n'
text=text.replace('#print axioms quotient','#print axioms sp\n#print axioms vp\n#print axioms R_nonneg\n#print axioms unit_value\n#print axioms iter_ok\n#print axioms quotient')
text='import Discriminant23ClassLogDerivative\nimport DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation\n'+text+'\n'+take('Field')+'\n'+take('EndTarget')
Path('ThetaCertified.lean').write_text(text,encoding='utf8')
