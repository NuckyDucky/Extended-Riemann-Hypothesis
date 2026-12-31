from pathlib import Path
src=Path('ThetaFull.lean').read_text(encoding='utf8').splitlines()
def span(i,j): return '\n'.join(src[i-1:j])+'\n'
def take(name):return Path(name+'.txt').read_text(encoding='utf-8-sig')
extra=Path('ThetaNumerics.lean').read_text(encoding='utf8').split('-- KernelTest')[0]
text='import Mathlib.Tactic.IntervalCases\n'+extra+'\n'+span(40,47)+span(544,545)+span(570,586)+'end OrbThetaFull30\nnamespace OrbThetaFull30.Quad\n'+span(650,2874)+span(2878,2881)+span(2947,2952)+span(4376,4384)+span(4420,4423)+'end\nend OrbThetaFull30.Quad\n'+span(4446,4456)+'end OrbThetaFull30\n'+take('Integrate')+'\n'+take('GridProof').split('theorem line1 :')[0]+'end OrbThetaEval\n'
Path('ThetaPilot.lean').write_text(text.replace('OrbThetaFull30','OrbThetaTrialGrid'),encoding='utf8')
