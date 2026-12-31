"""Independent finite arithmetic tests for Tao31. All values are exact."""
from fractions import Fraction as Q
from math import prod, comb
import json

def filt(roots, x):
    for z in roots:
        x=[y-z*t for t,y in zip(x,x[1:])]
    return x[0]

def lag(nodes,x):
    return [prod((x-y)/(z-y) for y in nodes if y!=z) for z in nodes]

counts=dict(jet=0,grid=0,alias=0,optimal=0,confluent=0)
for d in range(1,13):
    for rho in [Q(0), Q(1,4), Q(2,3), Q(99,100)]:
        for j in range(d):
            for shift in range(4):
                x=[comb(n,j)*rho**(n-j) if n>=j else Q(0) for n in range(shift,shift+d+1)]
                assert filt([rho]*d,x)==0
                counts['jet']+=1
        r=(-(1+rho)/(1-rho))**d
        b=[(-1-rho)**j-r*(1-rho)**j for j in range(d)]
        for k in range(d+1):
            assert r+sum(b[j]*comb(k,j)*rho**(k-j) for j in range(min(k+1,d)))==(-1)**k
        assert abs(r)*((1-rho)/(1+rho))**d==1
        counts['confluent']+=1
        if not rho: continue
        for l in [16,64,256,1024]:
            zs=[rho*(1-Q(i,l)) for i in range(d)]
            bs=lag(zs,Q(1))
            for k in range(d):
                assert sum(b*z**k for b,z in zip(bs,zs))==1
                counts['alias']+=1
            xs=[Q(1)]+zs
            coeff=lag(xs,Q(-1))
            F=[sum(b*z**k for b,z in zip(coeff,xs)) for k in range(d+1)]
            assert F==[(-1)**k for k in range(d+1)]
            assert filt(zs,F)==coeff[0]*prod(1-z for z in zs)
            assert abs(coeff[0])*prod((1-z)/(1+z) for z in zs)==1
            counts['grid']+=1
            gap=1/abs(coeff[0])-((1-rho)/(1+rho))**d
            assert gap>=0 and (l==16 or d==1 or gap<last)
            last=gap
            counts['optimal']+=1
print(json.dumps(counts))
