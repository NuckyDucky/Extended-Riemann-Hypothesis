from pathlib import Path
src=Path('ThetaFull.lean').read_text(encoding='utf8')
imports=''.join(x+'\n' for x in src.splitlines() if x.startswith('import Mathlib.'))
def block(name):return '\n-- '+name+'\n'+Path(name+'.txt').read_text(encoding='utf-8-sig')
Path('ThetaNumerics.lean').write_text(imports+block('NatEval')+block('Round')+block('PiSeed')+block('KernelBridge')+block('Poly')+'\nend\nend OrbThetaEval\n'+block('KernelTest'),encoding='utf8')
