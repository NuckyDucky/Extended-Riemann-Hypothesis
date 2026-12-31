"""Independent check of radial thresholds and asymptotic constants, after fitting."""
from pathlib import Path
import sys,json
p=Path(__file__).resolve().parent
work=p.parents[3]
sys.path[:0]=[str(work/'orb-integrated30/oldpy'),str(work/'hex-final31')]
sys.argv=['','180']
import GridBalls as gb
from flint import arb,acb,acb_mat,ctx
from math import prod
u=gb.roots+[gb.root(j) for j in range(6,11)]
q=[(acb(0,2)*z.log()).exp() for z in u]
a=[1/z.sqrt() for z in u]
masks=[]
for r,R in [(2,arb('.5')),(6,arb('.69')),(10,arb('.775'))]:
    assert abs(q[r-1])<R<abs(q[r])
    masks.append(dict(rank=r,p_last=abs(q[r-1]).str(15),R=R.str(5),p_next=abs(q[r]).str(15),critical=(abs(q[r-1])*abs(q[r])).sqrt().str(15)))
r,R=2,arb('.5')
assert abs(q[r-1])*abs(q[r])<R**2
K=acb_mat([[a[i].conjugate()*a[j]/(1-q[i].conjugate()*q[j]/R**2) for j in range(r)] for i in range(r)])
Z=a[r]*prod(1-q[r]/q[j] for j in range(r))
v=acb_mat([[-Z*a[i].conjugate()/(1-q[i].conjugate()*q[r]/R**2)] for i in range(r)])
c=K.solve(v)[1,0]
d=c/(1-q[1]/q[0])
assert abs(d)>0
ans=[]
for x in json.loads((p.parent/'Causal540.json').read_text())['observations']:
    if x['r']!=r:continue
    M=x['M']
    jump,phase=arb(x['jump_error']),arb(x['phase_error'])
    expected=abs(u[1]*d*(q[1]/q[2])**M)/2
    ans.append(dict(M=M,phase_over_prediction=(phase/expected).str(11),jump_over_prediction=(jump/(4*M*expected)).str(11),jump_over_phase=(jump/phase).str(11)))
print(json.dumps(dict(thresholds=masks,coefficient=d.str(22),comparisons=ans),indent=2))
