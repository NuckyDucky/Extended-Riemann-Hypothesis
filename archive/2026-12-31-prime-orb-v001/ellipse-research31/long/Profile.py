"""Numerical Fourier check of the gamma model alone. No arithmetic inputs."""
import os
for key in ['OMP_NUM_THREADS','OPENBLAS_NUM_THREADS','MKL_NUM_THREADS']:os.environ[key]='1'
import numpy as np
import math,json,pathlib,hashlib

def model(N=8192,K=64):
    # e^(-gamma v)/Gamma(1+v) from Euler's convergent product.
    t=np.arange(N)*2*math.pi/N
    v=np.expm1(1j*t)
    prod=np.ones(N,dtype=np.complex128)
    for n in range(1,K):
        prod*=(1+v/n)*np.exp(-v/n)
    tail=np.zeros(N,dtype=np.complex128)
    for j in range(2,16):
        # Euler-Maclaurin sum n>=K n^-j
        s=K**(1-j)/(j-1)+.5*K**(-j)+j*K**(-j-1)/12
        s-=j*(j+1)*(j+2)*K**(-j-3)/720
        s+=math.prod(range(j,j+5))*K**(-j-5)/30240
        tail+=(-1)**(j+1)*s*v**j/j
    return t,v,v*prod*np.exp(tail)

def root(k,model):
    t,v,w=model
    weight=w*np.exp(-1j*k*t)
    def evaluate(p):
        return (weight*np.exp(p*v)).mean().real
    a,b=k-1.,float(k)
    assert evaluate(a)>0 and evaluate(b)<0
    for _ in range(46):
        c=(a+b)/2
        if evaluate(c)>0:a=c
        else:b=c
    return (a+b)/2
if __name__=='__main__':
    target=math.pi**2/6-1.2020569031595942854
    m1,m2=model(),model(16384,128)
    results=[]
    for k in (8,16,32,64,128,256,512,1024):
        p1,p2=root(k,m1),root(k,m2)
        results.append(dict(k=k,P_root=p2,scaled_shift=p2*(k-p2),
                            scaled_residual=p2*(k-p2)-target,grid_difference=abs(p1-p2)))
    print(json.dumps(dict(sha256=hashlib.sha256(pathlib.Path(__file__).read_bytes()).hexdigest(),
        limit=target,results=results,scope='Fourier quadrature of the gamma profile only, binary64 and asymptotic tail expansion. No actual prime or ellipse asymptotic is inferred.'),indent=2))
