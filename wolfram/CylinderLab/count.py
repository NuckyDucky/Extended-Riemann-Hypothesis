"""One horizontal half-edge and the Euler phase at the outside. No use of a zero table.
The full symmetric rectangle is [-1,2] x [-50i,50i]."""
from certify import *
ctx.prec=448
H=50
scale=10**35
center=acb(arb(5)/4,H)
rad=arb(3)/4
sample=arb(5)/4
outer=arb(5)
deg,nodes=68,112
roots=[(acb(0,2)*arb.pi()*j/nodes).exp() for j in range(nodes)]
data=[scale*val(center+sample*w) for w in roots]
# On |s-center|<=5 the entire fold is bounded by sum 32*n*integral_1^inf t^6 exp(-n*t)dt.
# That integral <=1957 e^-n/n. Hence Cauchy bound 50000 before scaling.
# Discrete coefficients alias k+j*nodes. Ball radii retain model evaluation errors.
coeff=[sum((v*roots[-(j*k)%nodes] for j,v in enumerate(data)),acb(0))/(nodes*sample**k) for k in range(deg+1)]
a=(sample/outer)**nodes
r=rad/outer
err=(scale*50000*(a/(1-a)+r**(deg+1))/(1-r)).upper()
deriv=sum((k*abs(z)*rad**(k-1) for k,z in enumerate(coeff) if k),arb(0)).upper()
def evaluate(x):
    z=acb(0)
    for v in reversed(coeff):z=z*x+v
    return z
# A whole subarc is in the left endpoint polynomial disk of radius
# err + derivative * width. If the disk misses zero its principal phase increment is exact.
pieces=[]
def trace(x,y,v,w,depth=0):
    if abs(v)>err+abs(y-x)*deriv:
        e=acb(arb(0,err),arb(0,err))
        ratio=(w+e)/(v+e)
        turn=ratio.arg()/arb.pi()
        assert abs(turn)<arb('.51')
        pieces.append(turn)
        return
    if depth>=24:raise ArithmeticError((x,v,err,deriv))
    mid=(x+y)/2
    m=evaluate(mid)
    trace(x,mid,v,m,depth+1)
    trace(mid,y,m,w,depth+1)
trace(rad,-rad,evaluate(rad),evaluate(-rad))
s=acb(2,H)
Q=arb(23).sqrt()/(2*arb.pi())
vertical=(s.lgamma().imag+H*Q.log())/arb.pi()
for p in [2,3,5]:
    z=(-s*arb(p).log()).exp()
    f=1+z+z*z if p<5 else 1-z*z
    assert f.real>0
    vertical-=f.arg()/arb.pi()
# each omitted local log contributes <= -2 log(1-p^-2), ramified included
allow=(2*(8*arb.pi()**2/75).log()/arb.pi()).upper()
horizontal=sum(pieces,arb(0))
total=2*(vertical+horizontal+arb(0,allow))
count=total.unique_fmpz()
print(err,deriv,len(pieces),vertical,horizontal,total,count,sep='\n')
assert count is not None
brackets=json.loads(Path('brackets.json').read_text())
for b in brackets:
    assert 1<arb(b['center'])<H-arb('.01') and b['left']*b['right']==-1
assert count==2*len(brackets)
Path('winding.json').write_text(json.dumps(dict(height=H,scale=scale,nodes=nodes,degree=deg,
    error=str(err),derivative_bound=str(deriv),subarcs=len(pieces),vertical_pi=str(vertical),
    horizontal_pi=str(horizontal),remaining_euler_pi=str(allow),
    lower=str(total.lower()),upper=str(total.upper()),total=int(count),positive=len(brackets)),indent=2))
