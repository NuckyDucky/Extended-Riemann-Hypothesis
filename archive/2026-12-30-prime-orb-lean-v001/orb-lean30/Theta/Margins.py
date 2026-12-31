"""Human-readable exact enclosure margins for the kernel grid checks."""
from pathlib import Path
from ast import literal_eval
from fractions import Fraction
import re

s=Path('Theta.lean').read_text(encoding='utf8')
w=literal_eval(s.split('def weights : List ℤ :=')[1].split('def digits')[0].strip())
assert (sum(w)*64,sum(map(abs,w)))==(661263482880,86254433020)
for sig,t,A,n in re.findall(r'theorem exact(\w+) : check grid\w+ (\d+) (\d+) \((-?\d+)\)',s):
    t,A,n=map(int,(t,A,n))
    data=literal_eval(s.split('def grid'+sig+' : List (List ℕ) :=')[1].split('theorem exact')[0].strip())
    cols=[sum(v//10**(23*i)%10**23-2*10**21 for v in row for i in range(16)) for row in data]
    y=sum(a*b for a,b in zip(w,cols,strict=True))
    err=256*sum(map(abs,w))
    d=4*t*t+10**16
    pole=Fraction(2*A*10**16,d)
    vals=[Fraction(y+j*err,661263482880*10**21)-pole for j in [-1,1]]
    lower=(vals[0]*10**18)//1
    upper=-((-vals[1]*10**18)//1)
    assert n*10**5<=lower<=upper<=(n+1)*10**5
    print(sig,t,'units 10^-18',lower,upper,'margins',lower-n*10**5,(n+1)*10**5-upper)
