"""Independent arithmetic, sampled quadrature and source-pin checks. No Lean build."""
import math as m
from pathlib import Path
from hashlib import sha1,sha256
import json
here=Path(__file__).resolve().parent
base=here.parents[1]
op=base/'openai'
tree={a["path"]:a['sha'] for a in json.loads((op/'PinTree.json').read_text('utf-8-sig'))}
files=list((op/'pin').rglob('*.lean'))
for f in files:
    b=f.read_bytes()
    assert sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()==tree[f.relative_to(op/'pin').as_posix()]
d=0.739
for i in range(100): d=m.cos(d)
r=2*(1-d)**2/(3*(2+d*d))
z=2*(1-d)
w=2+d
for trial,I,T,S in [(z,1,0,0),(w,0,.5,0),(0,0,0,1/3)]:
    assert abs(trial*(w-trial)/(z*(w-z))-I)<1e-14
    assert abs(trial*(trial-z)/(2*w*(w-z))-T)<1e-14
    assert abs((trial-z)*(trial-w)/(3*z*w)-S)<1e-14
    assert abs(trial**2/(6*(2+d*d))-((1-r)*T+r*I))<1e-14
for j in [1,23,100000,10**8]:
    L=2*j+98
    assert (L+4)*j+196 == L*(j+2)
    assert (L+2)*j+98 == L*(j+1)
A,B=[0]*65,[0]*65
for a in range(-13,14):
    for b in range(-13,14):
        for row,n in ((A,a*a+a*b+6*b*b),(B,2*a*a+a*b+3*b*b)):
            if 0<n<=64:row[n]+=1
def on_line(N):
    # Composite Simpson on [0,4], n up through 64. Supplemental floating check only.
    tbl=[]
    for k in range(N+1):
        u=4*k/N
        t=2*m.pi/m.sqrt(23)*m.exp(u)
        coeff=8*m.exp(u/2)*(1 if k in (0,N) else 2 if k%2==0 else 4)/(3*N)
        a=m.fsum(A[n]*m.exp(-n*t) for n in range(1,65))
        b=m.fsum(B[n]*m.exp(-n*t) for n in range(1,65))
        tbl.append((u,coeff*(a+2*b),coeff*(a-b)))
    def char(y):return m.fsum(v*m.cos(y*u) for u,w,v in tbl)
    lo,hi=5.1,5.125
    assert char(lo)>0>char(hi)
    for _ in range(40):
        mid=(lo+hi)/2
        if char(mid)>0:lo=mid
        else:hi=mid
    x=(lo+hi)/2
    return {'N':N, 'gamma':x, 'mass':m.fsum(w*m.cos(x*u) for u,w,v in tbl)-3/(x*x+0.25), 'character_derivative':-m.fsum(u*v*m.sin(x*u) for u,w,v in tbl)}
result={'Lean_files_matching_pin':len(files),'PDF_SHA256':sha256((op/'Paper.pdf').read_bytes()).hexdigest(), 'delta':d, 'r':r,'coefficient_I_sqrt':(1-d)/3, 'at_23_M2_units_log_squared':[(2*j-1)*(1-d) for j in (1,2,3)],'quadrature':[on_line(x) for x in (1024,4096)]}
print(json.dumps(result,indent=2))
