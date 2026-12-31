"""Blind winding discrimination on modulated copies of direct measurements.
Differences include the hardest pi, e, and joint pairs at B=800.
"""
import json
from Measured import arb,acb,pi,I,A,recover,load,obs,ctx

def phase(x): return (2*pi*I*x).exp()
def distance(x): return abs(x-(x+arb(1)/2).floor())
def choose(a,b,radius):
    assert all(z.real>0 or abs(z.imag)>0 for z in (a,b))
    alpha,beta=a.arg()/(2*pi), b.arg()/(2*pi)
    scores=[]
    for k in range(-radius,radius+1):
        p=distance(alpha-k*A[0])
        e=distance(beta-k*A[1])
        scores.append((k,p,e,p.max(e)))
    def win(j):
        row=min(scores,key=lambda s:float(s[j].upper()))
        assert all(test[0]==row[0] or row[j]<test[j] for test in scores)
        return row[0]
    return [win(i) for i in (1,2,3)]
def run():
    data=obs(load("Repeat800.json"))
    ctx.dps=540
    # Lift candidates in the local chart. Values are independently decoded.
    labels=[-800,-729,-445,-134,-1,0,1,311,728,800]
    assert all(any(k+d in labels for k in labels) for d in (355,666,1457))
    base=load("Measured.json")[-1]['estimates'][4]['scalar_winding']
    rows=[]
    for target in labels:
        m=target-base
        shifted=[[v*phase(a*m) for v in channel] for a,channel in zip(A,data[1:])]
        # exp(2πimk)=1 exactly at *every* integer k. Same unshifted array.
        signals=[list(zip(data[0],q)) for q in shifted]
        angles=[]
        for a,s in zip(A,signals):
            z,w=recover(s,4)
            assert z.real>0 or z.real<0
            ell=z.log() if z.real>0 else (-z).log()+I*pi
            angles.append(w*(-a*ell).exp())
        found=choose(*angles,800)
        assert found==[target]*3
        rows.append(dict(modulation=m,pi=found[0],e=found[1],joint=found[2]))
    print(json.dumps(dict(N=800,index=4,baseline=base,records=rows),indent=2))
if __name__=='__main__':run()
