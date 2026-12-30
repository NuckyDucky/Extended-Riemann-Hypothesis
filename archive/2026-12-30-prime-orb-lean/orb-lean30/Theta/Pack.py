"""Generate the eight finite *input tables* from the paper's integer intervals.

No Lean, filesystem mutation outside this directory, floating point, or
claimed validation of analytic truncation. Each 16-position chunk packs
the samples with the earliest block in the units place. The Lean kernel
independently decodes every digit and evaluates the signed sums.
"""
from fractions import Fraction as F
from pathlib import Path
from hashlib import sha256
from runpy import run_path
p=Path('../../orb-integrated30/package/source/checks/ThetaCertificate.py')
assert sha256(p.read_bytes()).hexdigest()=='abe8dc231237045f10a8765c565f85472e3aefc9029a1eccc7dc7360b1230e4b'
m=run_path(str(p))
tab=m['samples']()
S=m['S']
scale=10**21
base=10**23
T=10**8
w,den=m['weights']()
assert den==661263482880
def centre(i):
    k=(i.l*scale)//S
    assert k*S<=i.l*scale<=i.r*scale<=(k+1)*S
    assert 0<=k+2*scale<base
    return k+2*scale
def matrix(t):
    angle=m['I'].rat(F(t,T*960))
    c,s=(m['series'](angle,kind) for kind in ('cos','sin'))
    x,y=m['ONE'],m['ZERO']
    v=[]
    for f,d in tab:
        v.append((centre(x*f),centre(x*d)))
        x,y=c*x-s*y,s*x+c*y
    for row in range(2):
        yield [[sum(v[15*(k*16+i)+j][row]*base**i for i in range(16))
            for k in range(16)] for j in range(16)]
lines=[]
for key,t,nf,nd in [('A',287133975,-19173,602635496879),('B',287133995,19587,602635361504),
     ('Two',574267970,-5096256149,-4492736904),('Three',861401955,-48437670,22506539)]:
    for data,col,n,pole in zip(matrix(t),['F','D'],[nf,nd],[3,0]):
        tag=col+key
        def enc(v):
            return '[\n   '+',\n   '.join(map(str,v))+']'
        lines.append(f'def grid{tag} : List (List ℕ) :=\n  ['+',\n   '.join(map(enc,data))+']\n')
        lines.append(f'theorem exact{tag} : check grid{tag} {t} {pole} ({n}) = true := by\n  decide +kernel\n#print axioms exact{tag}\n')
        print(tag,len(data),len(data[0]),'words of 16 digits',t,pole,n)
Path('Grids.txt').write_text('\n'.join(lines),encoding='utf8')
