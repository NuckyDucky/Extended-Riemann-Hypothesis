"""Bounded-error midpoint and height-grid test. See Dottie.md for error proof."""
from decimal import Decimal as D, getcontext
import json
getcontext().prec=60
N=8192
M=80
pi=D('3.14159265358979323846264338327950288419716939937510')
alpha=2*pi/D(23).sqrt()
A=[0]*33
B=[0]*33
for x in range(-8,9):
    for y in range(-8,9):
        for f,t in ((x*x+x*y+6*y*y,A),(2*x*x+x*y+3*y*y,B)):
            if 1<=f<=32: t[f]+=1
U=[a+2*b for a,b in zip(A,B)]
V=[a-b for a,b in zip(A,B)]
assert all(abs(V[n])<=U[n]<=6*n for n in range(1,33))
def pair(x):
    x=x/64
    v=-x*x
    a=c=D(1)
    b=s=x
    for k in range(1,23):
        a=a*v/(2*k*(2*k-1))
        b=b*v/(2*k*(2*k+1))
        c+=a
        s+=b
    for _ in range(6): c,s=c*c-s*s,2*c*s
    return c,s
mass=[D(0)]*(M+1)
char=[D(0)]*(M+1)
der=[D(0)]*(M+1)
for i in range(N):
    u=D(3)*(2*i+1)/(2*N)
    q=(-alpha*u.exp()).exp()
    a=b=D(0)
    for k in range(32,0,-1):
        a=(a+U[k])*q
        b=(b+V[k])*q
    factor=6*(u/2).exp()/N
    a*=factor
    b*=factor
    c,s=pair(5*u)
    d,e=pair(u/400)
    for j in range(M+1):
        mass[j]+=c*a
        char[j]+=c*b
        der[j]-=u*s*b
        c,s=c*d-s*e,s*d+c*e
for j in range(M+1):
    t=5+D(j)/400
    mass[j]-=3/(t*t+D('.25'))
assert max(mass)<D('-.0018')
assert max(der)<D('-.0033')
assert char[40]>D('.00007') and char[50]<D('-.00004')
print(json.dumps(dict(N=N,grid='5 + j/400, j=0,...,80',mass_max=str(max(mass)),character_derivative_max=str(max(der)),C_5_100=str(char[40]),C_5_125=str(char[50])),indent=2))

