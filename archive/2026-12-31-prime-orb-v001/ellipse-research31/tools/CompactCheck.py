"""Small double precision cross-check only. No certified error for the numerical transforms."""
from math import pi, sqrt, log, exp, isqrt
from cmath import exp as cexp
import json
B=100000
k=2*pi/sqrt(23)
def reps(a,b):
    r=[0]*(B+1)
    y0=isqrt(4*a*B//23)
    for y in range(-y0,y0+1):
        d=isqrt(4*a*B-23*y*y)
        for x in range(-((d+y)//(2*a)), (d-y)//(2*a)+1):
            r[a*x*x+x*y+b*y*y]+=1
    return r
p1,p2=reps(1,6),reps(2,3)
coeff=[[(a+2*b)/2 for a,b in zip(p1,p2)],[(a-b)/2 for a,b in zip(p1,p2)]]
turn=[]
composite=bytearray(B+1)
for p in range(2,B+1):
    if composite[p]: continue
    for j in range(2*p,B+1,p): composite[j]=1
    if p2[p]!=2: continue
    power,j=p,1
    while power<=B:
        if j%3: turn.append((log(power),3*log(p)/power**2))
        power*=p
        j+=1
def derivative(i,t):
    val=der=0j
    for m in range(-200,201):
        x=m/40
        u=exp(abs(x))
        f=0.
        for n in range(1,65):
            a=k*n*u
            f+=coeff[i][n]*a*(a-2)*exp(-a)
        g=cexp((2+1j*t)*x+max(-x,0))*f
        val+=g
        der+=x*g
    return der/val
out=[]
for t in [0,1,3,6,10]:
    d=derivative(1,t)-derivative(0,t)
    raw=sum(v*cexp(-1j*t*x) for x,v in turn)
    err=abs(d-raw)
    assert err<3*(log(B)+1)/B
    out.append(dict(t=t,theta=[d.real,d.imag],direct=[raw.real,raw.imag],difference=err))
print(json.dumps(dict(limit=B,turn_powers=len(turn),tail_bound=3*(log(B)+1)/B,checks=out),indent=2))
