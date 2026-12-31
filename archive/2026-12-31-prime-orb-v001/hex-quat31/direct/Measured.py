"""Two independent operators on the frozen integral observations, no prior roots.
Use -B, python-flint 0.9.0. Outputs finite estimates, not asymptotic error bounds.
"""
from flint import arb,acb,ctx
import json,os
from pathlib import Path
if not __debug__: raise RuntimeError('Enable assertions')
base=Path(os.getenv('SPIN31_RUN',Path(__file__).resolve().parent))
ctx.dps=1440
I,pi=acb(0,1),arb.pi()
A=[1/pi,1/arb(1).exp()]
def unpack(x): return acb(*map(arb,x))
def fmt(z): return [x.str(620) for x in (z.real,z.imag)]
def load(f): return json.loads((base/f).read_text('utf-8-sig'))
def obs(row):return [[unpack(v) for v in channel] for channel in row['observations']]
def sub(x,y): return x[0]-y[0],x[1]-y[1]
def bar(x): return x[0].conjugate(),-x[1]
def mul(x,y):
    z,w=x; a,b=y
    return z*a-w*b.conjugate(), w*a.conjugate()+z*b
def inv(x):
    d=abs(x[0])**2+abs(x[1])**2
    assert d>0
    return tuple(y/d for y in bar(x))
def piv(s,n,k):
    M=[[s[i+j+k] for j in range(n+1)] for i in range(n+1)]
    diag=[]
    for j in range(n+1):
        p=M[j][j]
        diag.append(p)
        for i in range(j+1,n+1):
            c=mul(M[i][j],inv(p))
            for h in range(j+1,n+1): M[i][h]=sub(M[i][h],mul(c,M[j][h]))
    return diag
def recover(s,n):
    a,b=piv(s,n,0),piv(s,n,1)
    def invert_order(v):
        y=v[-1]
        for x in v[-2::-1]:
            t=sub(x,bar(y))
            y=mul(mul(inv(t),y),t)
        return y
    L=invert_order([mul(v,inv(u)) for u,v in zip(a,b)])
    R=bar(invert_order([mul(bar(v),inv(bar(u))) for u,v in zip(a,b)]))
    assert abs(L[0].imag)>0 and abs(L[0].imag+R[0].imag)>0
    return L[0],-I*R[1]/(L[0].imag+R[0].imag)

def lift(z,w,a,N):
    assert abs(z.real)>0
    t=z.log() if z.real>0 else (-z).log()+I*pi
    assert w.real>0 or abs(w.imag)>0
    x=(w.arg()-t.imag*a)/(2*pi)
    def d(f): return abs(f-(f+arb(1)/2).floor())
    scores=[(d(x-j*a),j) for j in range(-N,N+1)]
    b,k=min(scores,key=lambda s:float(s[0].upper()))
    assert all(j==k or b<c for c,j in scores)
    odd=((z.imag*w.real)**2+(z.real*w.imag)**2)/(abs(z)**2*abs(w)**2)
    assert odd>0
    return dict(k=k,odd=odd.str(14),u=fmt(((t+2*pi*I*k)/(-2*I)).exp()))

def check(N):
    primary=load(f'Integral{N}.json')
    repeat=load(f'Repeat{N}.json')
    raw=obs(repeat)
    count=0
    for data in [primary]+([load('Baseline.json')] if N==100 else []):
        for s,t in zip(obs(data),raw):
            for x,y in zip(s,t):
                assert x.overlaps(y)
                count+=1
        for p,q in zip(data['estimates'],repeat['estimates']):
            assert unpack(p['root_estimate']).overlaps(unpack(q['root_estimate']))
    out=[]
    for n,item in enumerate(repeat['estimates']):
        row=dict(n=n,scalar=item['root_estimate'],scalar_winding=item['selected_lift'])
        for j,label in enumerate(('pi','e')):
            seq=list(zip(raw[0],raw[1+j]))[:2*n+2]
            z,w=recover(seq,n)
            row[label]=lift(z,w,A[j],N)
            assert row[label]['k']==row['scalar_winding']
        out.append(row)
    return dict(N=N,integral_overlaps=count,estimates=out)
if __name__=='__main__':
    print(json.dumps([check(n) for n in (100,200,400,600,800)],indent=2))

