"""Independent numerical check of HeightWindow.md using integer coefficient counts."""
import json
from math import exp, log, sqrt, pi, fsum

def saddle(H, kappa):
    def data(y):
        a = [(j*j, exp(-j*j*y)) for j in range(1, H+1)]
        z = fsum(x for j, x in a)
        mean = fsum(j*x for j, x in a) / z
        var = fsum((j-mean)**2*x for j, x in a) / z
        return z, mean, var
    lo, hi = 0.7, kappa
    for _ in range(70):
        t = (lo+hi)/2
        if t*data(t)[1] < kappa:
            lo = t
        else:
            hi = t
    t = (lo+hi)/2
    z, mean, var = data(t)
    phi = log(2*z)+kappa*(1+log(t/kappa))
    assert abs(t*mean-kappa)<1e-12 and kappa-t*t*var>0
    prefactor = sqrt(kappa/(kappa-t*t*var))
    result = dict(t=t, phi_bits=phi/log(2), prefactor=prefactor, unit_fraction=exp(-t)/z)
    if kappa == 1:
        result['cost_at_r_eq_n']=(log((4/9)*sqrt(pi))-0.5*(log(2)+1+phi))/(3*log(2))
    return result

def direct(H):
    multiplicity = {0:1}
    for s in range(1,257):
        updated = {}
        for i, count in multiplicity.items():
            for j in range(1,H+1):
                u = i+j*j
                updated[u] = updated.get(u,0)+2*count
        multiplicity = updated
        if s not in (16,64,256):
            continue
        assert sum(multiplicity.values())==(2*H)**s
        ratios = {}
        for kappa in (1,2,4):
            formula = saddle(H,kappa)
            predicted = s*formula['phi_bits']*log(2)+log(formula['prefactor'])
            ratios[kappa] = fsum(exp(log(count)-s*kappa*log(m/s)-predicted)
                                for m,count in multiplicity.items())
            if H==1:
                assert abs(ratios[kappa]-1)<1e-10
        yield s, ratios

if __name__=='__main__':
    out = {'coefficients_at_r_eq_n':{H:saddle(H,1) for H in (1,2,3,4,20)},
           'exact_sum_over_saddle_approximation':{H:dict(direct(H)) for H in (1,2,3,4)}}
    print(json.dumps(out,indent=2))
