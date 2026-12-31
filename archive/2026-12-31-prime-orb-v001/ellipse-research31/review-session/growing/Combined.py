"""Blend two estimates on the same growing prefix without a reference root."""
from Causal import run,arb,acb,base,I,ctx,sha,data,sys,json,Path
assert __debug__
def combine(M,r,R,edit):
    trial=run(M,r,R,edit)
    jump,phase=trial.pop('_raw')
    z=jump/phase
    assert z.real>0
    Y=phase*(-I*z.log(analytic=True)/(4*M-I)).exp()
    return dict(M=M,r=r,R=R,edit=edit,center=[Y.real.str(112),Y.imag.str(112)],raw=(jump,phase,Y))
def evaluate(x,u):
    jump,phase,Y=x.pop('raw')
    A=abs(phase-u)
    B=abs(Y-u)
    J=abs(jump-u)
    assert A>0 and B>0 and J>0
    x.update(phase=A.str(14),jump=J.str(14),combined=B.str(14),improvement=(A/B).str(13),
             normalized_gap=(J/A/(4*x['M'])).str(13))
    return x
if __name__=='__main__':
    jobs=[]
    for r,R in [(2,'.5'),(6,'.69'),(6,'.70'),(10,'.775'),(10,'.78')]:
        jobs.extend([(M,r,R,0) for M in (100,153,203,240,320)])
        jobs.extend([(M,r,R,1000000) for M in (203,320)])
    vals=[combine(*job) for job in jobs]
    ref=base.parent/'quadrature'/'Errors.json'
    u=acb(*next(x['reference'] for x in json.loads(ref.read_text()) if x['index']==1))
    vals=[evaluate(x,u) for x in vals]
    print(json.dumps(dict(source=sha(Path(__file__)),Causal=sha(base/'Causal.py'),data=sha(data),
          reference=sha(ref),dps=ctx.dps,rows=vals),indent=2))
