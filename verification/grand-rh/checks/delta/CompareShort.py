"""Independent finite input check of Short.md. Requires numpy, mpmath and powers.csv.
The small-U pilot uses a positive radius .48. It tests the integration formula,
not the asymptotic support, zero exclusion or the sign at large U.
"""
from pathlib import Path
import csv, math, cmath, hashlib, json
import numpy as np
import mpmath as mp
ROOT=Path(__file__).resolve().parent
U,M,R=6,5,.48
L=8*U
TOP=int(16*U*L/(2*math.pi))
STEP=80
PREC=180

def inputs(N):
    # Only integers through N. Jacobi's triangular recurrence for Delta/q.
    h=[(k*(k+1)//2,(-1)**k*(2*k+1)) for k in range(1,math.isqrt(2*N)+1)]
    tau=[0,1]
    for i in range(1,N):
        s=0
        for j,w in h:
            if j>i: break
            s+=(9*j-i)*w*tau[i-j+1]
        c,r=divmod(s,i)
        assert not r
        tau.append(c)
    b=[0,1]+[0]*(N-1)
    for p in range(2,N+1):
        if any(p%q==0 for q in range(2,math.isqrt(p)+1)): continue
        t=tau[p];d=p**11
        for w in (t*d,t**3-3*t*d):
            for i in range(p,N+1,p):
                b[i]+=w*b[i//p]-(d**3*b[i//(p*p)] if i%(p*p)==0 else 0)
    return tau[1:40*U+1], b[1:]

def horner(co,v):
    if v>1100:return mp.mpf(0)
    q=mp.exp(-v)
    s=mp.mpf(0)
    for a in reversed(co[:min(len(co),int(1100/v)+1)]):s=(s+a)*q
    return s

def grids(step):
    a,b=inputs(100*U*U)
    grid=[mp.mpf(k)/step for k in range(9*step+1)]
    def delta(u):
        x=mp.exp(u)
        return x**6*horner(a,2*mp.pi*x)
    p=[delta(u) for u in grid]
    def ga(k):
        y=mp.exp(mp.mpf(k)/step)
        return y**6*mp.exp(-y)
    def gb(k):
        v=4*mp.pi**2*mp.exp(mp.mpf(k)/step)
        return v**17*horner(b,v)
    left=list(range(-4*step,7*step+1))
    x={j:ga(j) for j in left}
    y={j:gb(j) for j in range(-7*step,13*step+1)}
    f=[mp.fsum(x[j]*y[i-j] for j in left)/step for i in range(len(grid))]
    print('central odd kernel relative error',mp.nstr(abs(f[0])/max(f),5),flush=True)
    return p,f

def dd(f,sign,step):
    # Log derivative of the completed function. Multiplicative constants cancel.
    scale=10**PREC
    A,B,C,D=[[0]*(TOP+1) for _ in range(4)]
    for i,y in enumerate(f):
        if not y: continue
        u=mp.mpf(i)/step
        e=mp.exp(1.5*u)
        w=y if i else y/2
        a=int(scale*w*(e+sign/e));b=int(scale*w*(e-sign/e))
        if not (a or b):continue
        # Harmonics from a single base angle. The derivative uses i = step*u.
        v=2*mp.pi*u/L
        c=int(scale*mp.cos(v));s=int(scale*mp.sin(v))
        prev,prevs=scale,0
        A[0]+=a*scale;C[0]+=i*b*scale
        z=2*c
        for j in range(1,TOP+1):
            A[j]+=a*c;B[j]+=b*s;C[j]+=i*b*c;D[j]+=i*a*s
            c,prev=z*c//scale-prev,c
            s,prevs=z*s//scale-prevs,s
    return [complex(mp.mpc(r,s)/mp.mpc(a,b)/step) for a,b,r,s in zip(A,B,C,D)]

def K(z):
    # Fourier transform of the normalized cos^6 bump including removable points.
    if abs(z)<1e-12:return 1.
    v=cmath.sinh(2*math.pi*z)/(2*math.pi*z)
    for a in (.5,1,1.5):
        if abs(z*z+a*a)<1e-12:
            return {0.5:.75,1.:.3,1.5:.05}[a]
        v*=a*a/(z*z+a*a)
    return v

def weights(z):
    s=(cmath.sinh(z/U)/(z/U))**U if z else 1
    c=cmath.cosh(R*cmath.sqrt(M*M-.25+(z-.5)**2))/math.cosh(R*M)
    w=cmath.exp(U*z)*c*K(z)*s
    return w,w*((1+z)**2+1),w*((1-z)**2+1)

def short():
    mp.mp.dps=PREC+15
    p,f=grids(STEP)
    h1=dd(p,1,STEP)
    h3=dd(f,-1,STEP)
    mp.mp.dps=35
    sums=[];norms=[0.,0.]
    for j,(a,b) in enumerate(zip(h1,h3)):
        t=j*2*math.pi/L
        g=complex(mp.digamma(7.5+1j*t))-math.log(2*math.pi)
        h=g+complex(mp.digamma(18.5+1j*t))-math.log(2*math.pi)
        d,e=g-a,h-b
        norms[0]=max(norms[0],abs(d));norms[1]=max(norms[1],abs(e))
        sums.append([((d+e)*w).real*(2 if j else 1)/L for w in weights(1.5+1j*t)])
    print('max abs logarithmic derivatives',norms,flush=True)
    assert max(norms)<4
    return [math.fsum(v) for v in zip(*sums)],norms

def control(n):
    # Check separately by directly summing the actual local traces at every prime power.
    # The Fourier series below only evaluates the real compact weight, without any L-data.
    path=ROOT/'powers.csv'
    a=np.array([weights(2j*math.pi*k/L) for k in range(4097)])
    assert U+R+2*math.pi+1<math.log(2**20)
    # The transform W is defined with +i*t*y. NumPy's inverse uses the same
    # positive sign, so the coefficients here must be W(-i*t).
    k=np.fft.irfft(a.conj(),n,axis=0)*n/L
    sums=np.zeros(3);total=0
    with path.open() as f:
        rows=csv.reader(f);next(rows)
        for line in rows:
            q,p,m,w,_=map(int,line)
            y=math.log(q)
            if abs(y-U)>R+2*math.pi+1:continue
            t=w/q**5.5
            s=(t**3-t)*math.log(p)/math.sqrt(q)
            r=y*n/L;j=int(r);u=r-j
            fx=(-u*(1-u)*(2-u)*k[j-1]+3*(1+u)*(1-u)*(2-u)*k[j]
                +3*(1+u)*u*(2-u)*k[j+1]-(1+u)*u*(1-u)*k[j+2])/6
            sums+=fx*s;total+=1
    return sums.tolist(),total

if __name__=='__main__':
    assert __debug__
    v,norms=short()
    a,n=control(2**16);b,n2=control(2**18);assert n==n2
    gap=max(abs(x-y) for x,y in zip(v,b))
    out=dict(U=U,M=M,pilotRadius=R,mesh=L,positiveSamples=TOP,deltaCutoff=40*U,cubeCutoff=100*U**2,
      mellinStep='1/'+str(STEP),precision=PREC,short=v,maxLogDerivatives=norms,control=b,controlCount=n,
      maxControlDrift=max(abs(x-y) for x,y in zip(a,b)),maxDifference=gap,
      powersSHA256=hashlib.sha256((ROOT/'powers.csv').read_bytes()).hexdigest(),
      scope='Floating point pilot of the prime-power formula at independent positive R. No asymptotic inference.')
    print(out)
    assert gap<1e-7
    (ROOT/'CompareShort.json').write_text(json.dumps(out,indent=2))
