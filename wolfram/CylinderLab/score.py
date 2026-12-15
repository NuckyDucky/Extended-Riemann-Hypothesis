"""Evaluate the frozen prediction only on complete held-out octaves."""
import json, numpy as np
from predict import digest,Path
for line in Path('frozen.sha256').read_text().splitlines():
    expected,name=line.split()
    assert digest(name)==expected,name
census=np.zeros(6,dtype='int64')
observed=[]
through=0
for k in range(1,38):
    file=Path(f'word{k}.txt')
    if not file.exists():break
    lines=file.read_text().splitlines()
    if len(lines)!=3 or len(lines[2].split())!=8196:break
    i,p,f,t,u,s,r,z=lines[0].split()
    assert int(i)==k and int(p)==sum(map(int,[f,t,u,s,r]))
    census+=list(map(int,[p,f,t,u,s,r]))
    cuts=np.fromstring(lines[1],sep=' ')
    assert len(cuts)==128
    if k>=26:
        observed.extend((cuts+previous_sum-previous_cuts)/np.exp2((k+np.arange(128)/128)/2))
    previous_cuts,previous_sum=cuts,float(z)
    through=k+1
a=np.loadtxt('forecast.tsv')[:len(observed)]
u=a[:,0]
d=np.c_[np.array(observed),a[:,2],a[:,1],a[:,3]]
def metrics(ar):
    result={'n':len(ar)}
    y=ar[:,0]
    for i,name in enumerate(['forecast','powers','scramble'],1):
        z=ar[:,i]
        result[name]=dict(rmse=float(np.mean((y-z)**2)**.5),correlation=float(np.corrcoef(y,z)[0,1]),
          same_sign=int((y*z>0).sum()),max_error=float(np.max(abs(y-z))),r2=float(1-np.sum((y-z)**2)/np.sum((y-y.mean())**2)))
    return result
dx=np.log(2)/128
m=int(.6/dx)
w=np.exp(-.5*(np.arange(-m,m+1)*dx/.10)**2)
w/=w.sum()
smooth=np.array([np.convolve(t,w,mode='valid') for t in d.T]).T
print('2^',through,census)
assert len(d)>2*m
report=dict(upper_power=through,counts=dict(zip(['primes','fixed','forward','reverse','swaps','ramified'],map(int,census))),
            raw=metrics(d),smoothed=metrics(smooth),octaves={k:metrics(d[u.astype(int)==k]) for k in range(26,through)})
print(json.dumps({k:v for k,v in report.items() if k!='octaves'},indent=2))
Path('metrics.json').write_text(json.dumps(report,indent=2))
for name,x,ar in [('scores',u,d),('smooth',u[m:-m],smooth)]:
    np.savetxt(name+'.tsv',np.c_[x,ar],delimiter='\t',header='log2x\tobserved\tforecast\tpowers\tscramble')
