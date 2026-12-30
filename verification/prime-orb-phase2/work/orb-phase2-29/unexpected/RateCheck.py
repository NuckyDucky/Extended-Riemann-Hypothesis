"""Floating-point consistency checks, separate from the strip certificate."""
from math import sin,exp
from cmath import exp as cexp

d=.7390851332151606416
s=sin(d)
rho=exp(-s)
p=s+1j*d
a=(1+p.conjugate())/2
K=4*exp(s)/abs(1+p.conjugate())

def check(n,tau):
    lam=2*tau/n
    L=1j*rho*(1-lam**2/(1+s))
    if tau==0:
        root=p
        pred=1
    else:
        pred=2*tau/(cexp(2*tau)-1)
        root=p-lam/a
        for j in range(6):
            U=L*cexp(root)
            T=L*cexp(-U)
            root-=(root-T)/(1+T*U)
    P=Q=1+0j
    for j in range(n):
        P,Q=cexp(L*Q),cexp(-L*P)
    zstar=cexp(root),root/L
    error=n*max(abs(P-zstar[0]),abs(Q-zstar[1]))
    complexerr=abs(a*n*(root-L*Q)/2-pred)
    return error, K*abs(pred),complexerr

print("Expected worst constant",K)
for tau in (0,.2,.3+.3j,1,1+1j,2+.5j):
    z=[check(n,tau) for n in (500,2001,10000,40001)]
    print("tau",tau,"limit",round(z[0][1],9),"scaled pair errors",*[round(x[0],9) for x in z],
          "last complex residual",round(z[-1][2],9))
    assert abs(z[-1][0]-z[-1][1])<.002 and z[-1][2]<.001

def exterior(H,C):
    X=C*H**1.5
    L=X+1j*(rho+H)
    lam=((1+s)*(-H+1j*X)/rho)**.5
    root=p-lam/a
    for j in range(8):
        U=L*cexp(root)
        T=L*cexp(-U)
        root-=(root-T)/(1+U*T)
    P=Q=1+0j
    j=0
    for stop in (round(10/H), round(20/H)):
        while j<stop:
            P,Q=cexp(L*Q),cexp(-L*P)
            j+=1
        er=max(abs(P-cexp(root)),abs(Q-root/L))
        print("exterior C",C,"H",H,"steps",stop,"max residual",format(er,'.3g'))
    assert er<1e-7
for C in (2,10):
    for H in (1e-3,1e-4,1e-5):
        exterior(H,C)
