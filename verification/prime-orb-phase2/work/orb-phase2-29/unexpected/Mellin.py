"""Numerical diagnostic at the rational field, mpmath 1.3.0. No zero data."""
from math import comb, ceil, sqrt
from mpmath import mp
mp.dps = 80
M=mp.mpf
a=M(9)/4

def poly(H):
    X=ceil(sqrt(4*H))
    N=H**2
    vals=[M(0)]*(N+1)
    logs=[mp.log(m) for m in range(1,X+1)]
    for k in range(H**3+1):
        u=2*H+mp.j*k/H
        den=(u-M('.5'))**2
        z=sum(mp.exp(-u*l) for l in logs)
        w=u*(u-1)*mp.power(mp.pi,-u/2)*mp.gamma(u/2)*z*(2*u-1)/den
        step=N/den
        mul=2 if k else 1
        for j in range(N+1):
            vals[j]+=mul*w.real
            w*=step
    return [mp.nint(v/(2*mp.pi*H)*2**N)/2**N / (M(N)**j)
            for j,v in enumerate(vals)]

def jets(p,x,scale,n):
    # series for P'(x-scale*u)/P(x-scale*u)
    P=[(-scale)**j*mp.fsum(p[k]*comb(k,j)*x**(k-j)
          for k in range(j,len(p))) for j in range(n+2)]
    q=[]
    for j in range(n+1):
        q.append((-(j+1)*P[j+1]/scale-sum(P[j-i]*q[i] for i in range(j)))/P[0])
    return q

def pair(p,n):
    q=jets(p,a,1,n+3)
    # Stencil kills the cleared pole term.
    f=[q[j]-M('6.25')*q[j+1]+13*q[j+2]-9*q[j+3] for j in range(n+1)]
    b=[sum(comb(j,i)*(-a)**i*f[i] for i in range(j+1))/64**j for j in range(n+1)]
    return sum((-1)**j*comb(n,j)*sum(comb(2*j,2*i)*b[i]*b[j-i]
           for i in range(j+1)) for j in range(n+1))

def rotation(p,R2):
    k=int(R2**2)
    q=jets(p,R2,R2,k)
    return sum(comb(2*k,2*j)*sum((-1)**i*comb(j,i)*q[k-j+i]
           for i in range(j+1))**2 for j in range(k+1))

def reference(x):
    s=M('.5')+mp.sqrt(x)
    return s*(s-1)*mp.pi**(-s/2)*mp.gamma(s/2)*mp.zeta(s)

if __name__=="__main__":
    print("Q, direct A_m=1, diagnostics at 80 decimals")
    print("H X max value error | slope error | pair at 32 | rotation at T=9")
    slope=mp.diff(reference,a)/reference(a)
    points=[a,M(0),-M(2)]
    records=[]
    for H in (4,7,10,13):
        p=poly(H)
        e=max(abs(mp.polyval(p[::-1],x)-reference(x)) for x in points)
        s=abs(jets(p,a,1,0)[0]-slope)
        g=pair(p,32)
        v=rotation(p,a)
        print(H,ceil(sqrt(4*H)),*(mp.nstr(y,22) for y in (e,s,g,v)),flush=True)
        records.append((e,s,g,v))
    assert records[-1][0]<1e-28 and records[-1][1]<1e-28
    assert max(abs(records[-1][i]-records[-2][i]) for i in (2,3))<1e-16
