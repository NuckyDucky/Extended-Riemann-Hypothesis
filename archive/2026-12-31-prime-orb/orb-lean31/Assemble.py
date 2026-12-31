"""Assemble standalone proof scopes from pinned files, leaving original work unchanged."""
from pathlib import Path
from hashlib import sha256
import re,sys
root=Path(__file__).resolve().parent
pins={'OrbLandauSigned31.lean': 'c5cf5b2443851afc8954e6d245a85be896bece7757dc3a06b2568f2aea5831b6', 'OrbTransform31.lean': 'feec197898c47aa875e5eb67cb874173ac9aed44bd0a9c74559cbe983ff72253', 'Boxes31.lean': '3ceadc9c24d7de434d1e9f37e56f046cc3d487c526748036c419f1db9cfe72e2', 'Blocks31.lean': 'd4039ff5d8b1b1e9a27365b538314819c5dc734bb55f35f8ccbdd9b544933f7f', 'OrbContinuous30.lean': 'a7eef07b032ca6f648393bacb5ac1a6def8282687d5c2506eb5caf395e8ea020'}
pins.update({'Placement31.lean':'66016677dcf9e229ec4a3d9824a867179c45a88f2d86cfb5e2c7a5b51c756702',
             'Limit31.lean':'b063ad617cd0610a199271a4377b094a29c5667a582c0896a9fe5ac7959d598f'})
def read(name):
    path=(root/name).resolve()
    data=path.read_bytes()
    if path.name in pins and sha256(data).hexdigest()!=pins[path.name]:
        raise ValueError('changed source '+str(path))
    return data.decode('utf-8-sig').replace('\r\n','\n')
def sub(src,a,b):
    if src.count(a)!=1:
        raise ValueError(str((a,src.count(a))))
    return src.replace(a,b)
def assemble(name, parts):
    imports={}
    parts_out=[]
    for file,src in parts:
        for dep in re.findall(r'^import .+$',src,re.M):
            if dep.strip()!='import Mathlib.Tactic':
                imports[dep.strip()]=None
        body=re.sub(r'^import .+$','',src,flags=re.M).strip()
        parts_out.append('/- '+file+' -/\n'+body+'\n')
    text='\n'.join(imports)+'\n\n'+'\n'.join(parts_out)
    target=root/'Landau31'/(name+'.lean')
    data=text.encode('utf-8')
    if '--write' in sys.argv:
        if target.exists() and target.stat().st_nlink!=1:
            raise ValueError(target)
        target.write_bytes(data)
    if target.read_bytes()!=data:
        raise ValueError('assembled source differs')
    print(name,len(text.splitlines()),sha256(data).hexdigest())
def signed():
    s=read('Landau31/OrbLandauSigned31.lean')
    s=s.replace('positive_part','positive_both')
    s=sub(s,'    (∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z) ∧\n      AnalyticOnNhd',
          '    Right delay (part V) b ∧ Right delay (part (-V)) b ∧\n    (∀ z : ℂ, b < z.re → 0 ≤ meromorphicOrderAt G z) ∧\n      AnalyticOnNhd')
    return sub(s,'  refine ⟨h,ok,fun z hz => ?_⟩','  refine ⟨pos,neg\',h,ok,fun z hz => ?_⟩')
def box():
    s=read('Boxes31/Boxes31.lean')
    cut=s[s.index('namespace PrimeOrb.Landau'):s.index('namespace PrimeOrb.Box26')]
    assert cut.startswith('namespace PrimeOrb.Landau\ndef laplace') and cut.count('def ')==1
    s=sub(s,cut,'')
    s=s.replace('simp [K,norm_mul,Complex.norm_exp]','simp [K,Complex.norm_exp]')
    s=s.replace('simp [f,indicator,h,norm_mul,Complex.norm_exp]','simp [f,indicator,h,Complex.norm_exp]')
    return s.rstrip()+'\nend\n'
def analytic():
    return [('The two parts of the Laplace integral',signed()),
        ('Principal parts and weights',read('Landau31/OrbTransform31.lean'))]
def reading():
    return analytic()+[('Logarithmic blocks',read('Blocks31/Blocks31.lean')),
        ('The two integrations',box()), ('One-sided strip exclusion',read('Proofs/Windows.lean.in'))]
def boundary():
    return reading()+[('Abel limits',read('Proofs/Abel.lean.in')),
        ('The closed left edge',read('Proofs/Closed.lean.in'))]
def trims():
    return [('The moving interval',read('Boxes31/Boxes31.lean')+'\nend\n'),('Trimming the endpoints',read('Proofs/Trim.lean.in'))]
def placement():
    p=read('Placement31/Placement31.lean')
    l=read('Placement31/Limit31.lean')
    defs=l[l.index('def lam '):l.index('variable {J c')].strip()
    assert defs in p
    return boundary()+[('Position of the first interval',p+'\nend\n'),
        ('The limiting strip',sub(l,defs,'')+'\nend\n'),
        ('Trimming the endpoints',read('Proofs/Trim.lean.in')),
        ('The prescribed first interval',read('Proofs/Placement.lean.in'))]
def arithmetic():
    pins.update({'Quadratic30.lean':'7ebab56d59d1f46f47bce7aa02a4880ea7835ec90a34a85ece0f26dc24527184',
      'TurnRam31.lean':'528e64ee231a851ab8f4138fe24919a95b911be0dd3b33766e2ba3989b5e8736'})
    src=read('../orb-lean30/Intervals/OrbContinuous30.lean')
    orders='noncomputable section\nnamespace PrimeOrb.Continuous\nopen OAI.NumberTheory.ExtendedRiemannHypothesis\n'
    orders+=src[src.index('def orderMatch (f F'):src.index('theorem match_of_cofinal')]
    orders+='end PrimeOrb.Continuous\nend\n#print axioms PrimeOrb.Continuous.remove_one\n'
    orders+=src[src.index('/- III. Pole order'):src.index('/- IV. Growth of the continued quotient')]
    return [('Real nonvanishing',read('../orb-lean30/Quadratic/Quadratic30.lean').replace('#check @quadratic_nonzero','')),
       ('The ramified prime',read('Ramified31/TurnRam31.lean')),
       ('Subtraction of the two orders',orders),
       ('The arithmetic specialization',read('Proofs/Arithmetic.lean.in'))]
if __name__=='__main__':
    if sys.argv[1]=='arithmetic':
        assemble('OrbSextic31',arithmetic())
    if sys.argv[1]=='placement':
        assemble('OrbPlaced31',placement())
    if sys.argv[1]=='trim':
        assemble('OrbTrim31',trims())
    if sys.argv[1]=='edge':
        assemble('OrbEdge31',boundary())
    if sys.argv[1]=='windows':
        assemble('OrbWindows31',reading())
    if sys.argv[1]=='abel':
        assemble('OrbAbel31',analytic()+[('Abel limits',read('Proofs/Abel.lean.in'))])
