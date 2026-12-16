"""Exact rational upper endpoints for the two interpolation remainders in README.md.
This checks number bounds, not evaluation of either Dirichlet polynomial."""
from fractions import Fraction as F
from math import factorial as fac
r=F(67,2048)
p=22*r
# Through degree 15, then a geometric majorant starting at degree 16.
exp_upper=sum(p**j/fac(j) for j in range(16))+p**16/fac(16)/(1-p/17)
dottie=76000*exp_upper*(11*r)**12/(2**11*fac(12))
liu=50*F(27,256)**14/(2**13*fac(14))
if dottie >= F(751,10**15):
    raise ValueError("Dottie truncation budget exceeded")
if liu >= F(148,10**29):
    raise ValueError("Liu truncation budget exceeded")
print('12 Dottie moments, raw polynomial < 7.51e-13')
print('14 local Liu moments, raw polynomial < 1.48e-27')
