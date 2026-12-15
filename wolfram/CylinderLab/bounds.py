"""Outward interval computations for inequalities in Forecast.md, not a proof assistant."""
from flint import arb,ctx
from pathlib import Path
import json
ctx.prec=192
L=arb(2).log()
U=38*L
lo=26*L
s2=arb(1)/25
record=json.loads(Path('refined.json').read_text())
fits=Path('frequencies.txt').read_text().splitlines()
assert len(record['rows'])==len(fits)==42
assert arb(record['center'])>arb('.01')
def frequency_error(r,x):
    v=arb(r['numerator'])/record['denominator']
    delta=abs(x-v)+arb(1)/record['denominator']
    assert v-delta>0 and v+delta<50
    return 2*L*delta*(U+s2*50)*(-s2*(v-delta)**2/2).exp()
fixed=sum(frequency_error(r,arb(x)) for r,x in zip(record['rows'],fits))
fine=sum(frequency_error(r,arb(r['numerator'])/record['denominator']) for r in record['rows'])
# For j>=50 use N_j <= 4*(j+2)^2. This intentionally loose polynomial
# bound also applies to BOTH signs together. Ratio <= ((53/52)^2)*exp(-101/50).
ratio=(arb(53)/52)**2*(-arb(101)/50).exp()
tail=4*52**2*L*2**19*(s2/8-50).exp()/(1-ratio)
arch=arb(3)/2*(-5*lo/2+25*s2/8).exp()/(1-(-arb(1)).exp())
# log n in [B+j,B+j+1): at most exp(B+j+1) terms and h <= 2 exp(-(B+j-U)^2/(2s^2)).
B=42*L
missing=4*(B+1)*(B/2+1-(B-U)**2/(2*s2)).exp()*2
small=arb('1e-80')
other=tail+arch+missing+small
print('j ratio, high zeros, higher archimedean terms, large powers, frozen, tightened')
for v in [ratio,tail,arch,missing,fixed+other,fine+other]:
    print(v.upper())
assert fixed+other<arb('2e-9') and fine+other<arb('1e-12')
