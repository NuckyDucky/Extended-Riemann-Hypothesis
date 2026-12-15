"""Tighten already successful line brackets. Not a source for the precommitted forecasts."""
from certify import *
ctx.prec=448
def value(t):
    return val(acb(arb(1)/2,t),True).real
def refine(s):
    t=arb(s)
    f=value(t)
    for h in ['1e-7','1e-12']:
        step=arb(h)
        slope=(value(t+step)-f)/step
        t=(t-f/slope).mid()
        f=value(t)
    v=int((t*10**18+arb('.5')).floor().unique_fmpz())
    left,right=[value(arb(v+i)/10**18) for i in [-1,1]]
    assert left*right<0 and abs(arb(v)/10**18-arb(s))<arb('1e-8')
    return dict(numerator=v,left=str(left),right=str(right))
if __name__=='__main__':
    a=value(arb(0))
    print('C(1/2)',a,flush=True)
    assert a>arb('.01')
    rows=[refine(s) for s in Path('frequencies.txt').read_text().splitlines()]
    assert all(y['numerator']-x['numerator']>2 for x,y in zip(rows,rows[1:]))
    Path('refined.json').write_text(json.dumps(dict(center=str(a),denominator=10**18,radius_units=1,rows=rows),indent=1))
    print('Tightened',len(rows),'sign changes at radius 1e-18')
