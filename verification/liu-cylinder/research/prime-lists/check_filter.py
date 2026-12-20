"""Numerical cross-check. Compare prime sums with the even archimedean formula.
Python 3 + NumPy. No assumed zeros, stored prime table, or SciPy required.
This tests normalization and signs, not the asymptotic theorem.
"""
from math import pi, sqrt, log, exp
import numpy as np
from numpy.fft import fft, ifft, fftfreq

def primes(N):
    s=np.ones(N+1,dtype=bool)
    s[:2]=False
    for k in range(2,int(sqrt(N))+1):
        if s[k]: s[k*k::k]=False
    return np.flatnonzero(s)

def times(a,b,p):
    # F_p[X]/(X³-X-1), ordinary multiplication and reduction.
    l,m,n=a
    x,y,z=b
    c=m*z+n*y
    d=n*z
    return ((l*x+c)%p,(l*y+m*x+c+d)%p,(l*z+m*y+n*x+d)%p)

def split(p):
    a=(0,1,0); q=(1,0,0); n=p
    while n:
        if n&1: q=times(q,a,p)
        a=times(a,a,p)
        n>>=1
    return q==(0,1,0)

def classes(p):
    # -23 is the discriminant. 23 is treated separately.
    if p==23: return 3
    if p==2: return 2
    if pow(-23,(p-1)//2,p)!=1: return 1
    return 0 if split(p) else 2

def traces(p,c,j):
    # Columns are trivial, sign, standard; rows are prime powers.
    out=np.ones((len(p),3))
    out[:,1]=np.where(c==3,0,np.where((c==1)&(j%2==1),-1,1))
    out[:,2]=np.select([c==3,c==0,c==1],[1,2,0 if j%2 else 2],
                          default=2 if j%3==0 else -1)
    return out

def psi(s):
    # Digamma recurrence followed by the asymptotic Bernoulli expansion.
    y=np.zeros_like(s)
    for _ in range(32):
        y-=1/s
        s=s+1
    t=1/s**2
    return y+np.log(s)-.5/s-t*(1/12-t*(1/120-t*(1/252-t*(1/240-t/132))))

def density_grid(n,half):
    dx=2*half/n; x=fftfreq(n)*n*dx
    t=2*pi*fftfreq(n,d=dx)
    y=np.exp(np.minimum(abs(x),5.))
    v=pi*y*y
    f0=np.zeros(n); f1=np.zeros(n)
    for k in range(1,32):
        w=v*(k*k)
        f0+=np.sqrt(y)*(4*w*w-6*w)*np.exp(-w)
        chi=pow(k,11,23)
        f1+=2*y**1.5*k*(-1 if chi==22 else chi)*np.exp(-w/23)
    a=2*pi*y/sqrt(23)
    f2=np.sqrt(y)*np.exp(-a)
    for k in range(1,45):
        f2*=(1-np.exp(-k*a))*(1-np.exp(-23*k*a))
    assert min(f0.min(),f1.min(),f2.min())>=0
    ghat=np.ones(n); moment=1.
    for f in [f0,f1,f2]:
        f=f/f.sum()
        moment*=np.sum(f*np.cosh(x/2))
        ghat*=fft(f).real
    return x,t,ghat,moment

def build(n,half,beta):
    x,t,ghat,moment=density_grid(n,half)
    dx=2*half/n
    if beta is None:
        hhat=ghat
    else:
        r=exp(-beta/2)
        hhat=(1+r*r-2*r*np.cos(t*beta))/(.25+t*t)*ghat
    # Numerically interpolate h at the prime-power log abscissas.
    hs=[ifft(hhat*(1j*t)**j).real/dx for j in range(5)]
    def h(u):
        assert np.max(abs(u))<half-1
        k=np.rint(u/dx).astype(int)
        z=u-k*dx
        return hs[0][k]+z*(hs[1][k]+z*(hs[2][k]/2+z*(hs[3][k]/6+z*hs[4][k]/24)))
    f=[]
    for b,a,c in [(.5,.25,-log(pi)/2),(.5,.75,log(23/pi)/2),
                   (1,.5,log(sqrt(23)/(2*pi)))]:
        f.append(2*(c+b*psi(a+1j*b*t).real))
    def arch(u):
        return np.array([(hhat*q*np.cos(t*u)).sum()/(2*half) for q in f])
    return moment,h,arch

def run(n,N,pts,beta,p,c):
    moment,h,arch=build(n,48,beta)
    B=1 if beta is None else beta*(1-exp(-beta))
    out=np.zeros((len(pts),3)); removed=out.copy()
    for j in range(1,1+int(log(N)/log(2))):
        use=j*np.log(p)<=log(N)+1e-12
        ell=np.log(p[use])
        a=traces(p[use],c[use],j)
        x=j*ell
        for i,v in enumerate(pts):
            terms=(ell*np.exp(-x/2)*(h(v-x)+h(v+x)))[:,None]*a
            out[i]+=terms[p[use]>23].sum(0)
            removed[i]+=terms[p[use]<=23].sum(0)
    out[:,0]-=2*B*moment*np.cosh(np.array(pts)/2)
    prediction=np.array([arch(v) for v in pts])
    if beta is None:
        out+=removed
    else:
        prediction-=removed
    change=np.array([[1,1,2],[1,-1,0],[1,1,-1]]).T/6
    return moment,out@change,prediction@change

if not __debug__:
    raise RuntimeError('Enable assertions to run this check.')

if __name__=='__main__':
    pts=[0.,.1,.6,1.7,2.4,3.2,4.,5.]
    p=primes(2000000)
    c=np.array([classes(int(v)) for v in p])
    assert [classes(v) for v in [2,5,23,59]]==[2,1,3,0]
    for beta in [None,.1]:
        print('Full train including 23, g alone' if beta is None else 'p>23, H*g, beta=0.1')
        for n,N in [(8192,200000),(16384,2000000)]:
            moment,y,z=run(n,N,pts,beta,p[p<=N],c[p<=N])
            print(f'grid={n}, p^j≤{N}, moment={moment:.12f}, largest |prime minus gamma|={abs(y-z).max():.3g}')
        print('x           identity           swap          turn      max error')
        for t,a,b in zip(pts,y,z):
            print(f'{t:4.1f}  {a[0]: .10e} {a[1]: .10e} {a[2]: .10e} {abs(a-b).max():.3g}')
        assert abs(y-z).max()<1.e-9 and np.all(y[:,:2]<0)
        if beta is None: assert abs(y[:,2]).max()<1.e-9
        else: assert np.all(y[:,2]<0)
    print('Passed floating-point checks. Tail and roundoff are not certified.')
