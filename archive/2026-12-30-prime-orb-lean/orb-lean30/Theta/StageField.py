from pathlib import Path
src=Path("ThetaFull.lean").read_text(encoding='utf8')
imports='import Discriminant23ClassLogDerivative\nimport DedekindZetaZeroFree.LFunctions.Dedekind.HolomorphicContinuation\nimport Mathlib.Tactic.Ring\nimport Mathlib.Tactic.FieldSimp\nimport Mathlib.Tactic.NormNum\n'
s=imports+'''namespace OrbThetaComplete
open Real Set Filter MeasureTheory
noncomputable section
'''
for name in ['noncomputable def alpha','def q₀','def lattice (','def latticeWeight','def oldFold','def oldGamma','def quarter','structure HalfPlane']:
 a=src.index('\n'+name)
 b=src.index('\n\n',a+1)
 s+=src[a:b]+'\n'
s+=src[src.index('theorem of_series'):].split('#print axioms of_series')[0]+'end\nend OrbThetaComplete\n'
s+=Path("Field.txt").read_text(encoding='utf-8-sig')
Path("ThetaFields.lean").write_text(s.replace('OrbThetaComplete','OrbThetaTrial').replace('OrbThetaField','OrbThetaTrialField'),encoding='utf8')
