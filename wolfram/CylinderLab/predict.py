"""Lock predictions before computing the held-out word."""
import numpy as np, hashlib
from pathlib import Path
from fit import extra
def digest(name):
    return hashlib.sha256(Path(name).read_bytes()).hexdigest()
if __name__=='__main__':
    assert digest('frequencies.txt')=='505c6c32ce30b957880d25908b9c4e3b0781d8473a4ba31af1d070f0eadc30f7'
    g=np.loadtxt('frequencies.txt')
    u=np.arange(26*128,38*128)/128
    x=np.exp2(u)
    m,b=extra()
    sums=np.r_[0.,np.cumsum(b)]
    power=(sums[m.searchsorted(x)]-sums[m.searchsorted(x/2)])/np.sqrt(x)
    arch=np.log((x-1)/(x/2-1))/np.sqrt(x)
    rho=.5+1j*g
    waves=(2*np.exp(1j*np.outer(np.log(x),g)))*(-np.expm1(-np.log(2)*rho)/rho)
    shuffled=np.exp(2j*np.pi*np.random.default_rng(829).random(len(g)))
    np.savetxt('forecast.tsv',np.c_[u,power,power+arch+waves.real.sum(1),power+arch+(waves@shuffled).real],delimiter='\t',header='log2x\tpower_only\tforecast\trandom_phase')
    for name in ['PLAN.md','spectrum.cpp','fit.py','predict.py','frequencies.txt','forecast.tsv']:print(digest(name),name)
