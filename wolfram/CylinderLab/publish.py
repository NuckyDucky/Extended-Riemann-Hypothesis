"""Generate a standalone instrument with the measured grid and all 42 wave contributions."""
import json
from pathlib import Path
import numpy as np
d=np.loadtxt('scores.tsv')
g=np.loadtxt('frequencies.txt')
u=d[:,0]*np.log(2)
rho=.5+1j*g
waves=2*(np.exp(1j*np.outer(u,g))*(-np.expm1(-np.log(2)*rho)/rho)).real
base=d[:,3]+np.log((np.exp(u)-1)/(np.exp(u)/2-1))*np.exp(-u/2)
assert np.max(abs(base+waves.sum(1)-d[:,2]))<1.e-11
m=int(.6*128/np.log(2))
w=np.exp(-.5*(np.arange(-m,m+1)*np.log(2)/12.8)**2)
w/=w.sum()
data=np.column_stack((d[:,0],d[:,1],base,d[:,4],waves))
smooth=np.array([np.convolve(a,w,'valid') for a in data.T]).T
assert np.max(abs(smooth[:,2]+smooth[:,4:].sum(1)-np.loadtxt('smooth.tsv')[:,2]))<1.e-11
stats=json.load(open('metrics.json'))
payload=json.dumps([g.tolist(),data.round(12).tolist(),smooth.round(12).tolist(),stats['counts']['primes']],separators=(',',':'))
Path('Cylinder.html').write_text(Path('view.template').read_text(encoding='utf8').replace('/*DATA*/',payload),encoding='utf8')
